#pragma once
/*
 * shared/stability_engine.hpp
 *
 * Self-contained, thread-safe, header-only reference stability engine for
 * planar Newtonian n-body relative equilibria with arbitrary positive masses.
 *
 * Compile with: g++ -O3 -march=native -fopenmp (no external libs required).
 *
 * Conventions:
 *   - Positions q = (x_0, y_0, ..., x_{n-1}, y_{n-1}) in R^{2n}
 *   - Positive masses m = (m_0, ..., m_{n-1}), normalized internally to sum m_i = 1
 *   - Center of mass shifted to 0: sum m_i q_i = 0
 *   - I = sum m_i |q_i|^2, U = sum_{i<j} m_i m_j / r_{ij}, omega^2 = U / I
 *   - CC residual: max_i |q_i - (1/omega^2) sum_{j!=i} m_j (q_i - q_j)/r_{ij}^3|
 *   - Mass-symmetrized Hessian H = (1/omega^2) M^{-1/2} (nabla^2 U) M^{-1/2}:
 *       P_{ij} = (3 e_{ij} e_{ij}^T - I_2) / (omega^2 r_{ij}^3)
 *       H_{ii} = sum_{j!=i} m_j P_{ij},   H_{ij} = -sqrt(m_i m_j) P_{ij} (i!=j)
 *   - Reduced space V_red = {e_x x sqrt(m), e_y x sqrt(m), M^{1/2} q, M^{1/2} J q}^perp
 *     has dimension d = 2n - 4. Using a complex Hermitian orthonormal basis of
 *     {sqrt(m), sqrt(m)*z}^perp in C^n, J_red = [[0, -I_{n-2}], [I_{n-2}, 0]] exactly.
 *   - Reduced linearization:
 *       A_red = [[0, I_d], [I_d + H_red, -2 J_red]]  in R^{2d x 2d}, d = 2n - 4.
 *   - Characteristic polynomial: det(lambda I - A_red) = P(lambda^2), deg(P) = d.
 *   - Strict linear stability <=> P(mu) has d distinct strictly negative real roots
 *     (certified via __float128 Hessenberg charpoly + Sturm sequence + Hermite Cholesky).
 */

#include <algorithm>
#include <cmath>
#include <complex>
#include <cstddef>
#include <limits>
#include <vector>

namespace moeckel {

struct StabilityOptions {
    bool fast_trace_reject = false;  // If true, skip eigensolver when T2 > 0 or T4 < 0
    bool compute_sturm = false;      // If true, run __float128 charpoly + Sturm + Hermite check
    double tol_re = 1e-9;            // Max |Re(lambda)| for spectral stability
    double tol_gap = 1e-6;           // Min gap between eigenvalues for strict linear stability
    double tol_im = 1e-6;            // Min |Im(lambda)| to avoid zero eigenvalues
    double min_dist = 1e-12;         // Collision guard
};

struct StabilityResult {
    bool valid = false;
    int n = 0;
    int d = 0;                       // 2n - 4 (degree of P(mu))

    double M_tot = 0.0;
    double m_max = 0.0;
    double f_max = 0.0;              // m_max / M_tot
    double R = 0.0;                  // m_max / (M_tot - m_max)

    double I = 0.0;
    double U = 0.0;
    double omega2 = 0.0;
    double min_rij = 0.0;

    double cc_residual = 0.0;        // Raw max_i |q_i - F_i/omega^2| (after COM shift)
    double cc_residual_rel = 0.0;    // Scale-invariant cc_residual / sqrt(I)

    double trH = 0.0;
    double trH2 = 0.0;
    double T2 = 0.0;                 // 2 tr(H) - 4n + 6
    double T4 = 0.0;                 // 2 tr(H^2) - 12 tr(H) + 4n - 6
    bool trace_unstable = false;     // T2 > 0 || T4 < 0

    std::vector<std::complex<double>> eigvals; // 4n - 8 reduced eigenvalues
    double max_real_part = 0.0;
    double min_imag_part = 0.0;
    double min_eig_gap = 0.0;

    bool eig_converged = false;
    bool spectrally_stable = false;
    bool linearly_stable = false;

    // Optional __float128 polynomial & Sturm/Hermite diagnostics
    bool sturm_ran = false;
    bool sturm_stable = false;       // All d roots of P(mu) strictly negative & distinct (Sturm)
    bool hermite_stable = false;     // All c_k > 0 and Hermite matrix Cholesky SPD
    double poly_odd_err = 0.0;       // Max |odd coeff| of det(lambda I - A_red) (sanity check)
    double min_hermite_pivot = 0.0;
    double min_poly_coeff = 0.0;
    std::vector<double> poly_P;      // Monic coefficients [c_0=1, c_1, ..., c_d] of P(mu)
};

namespace detail {

using f128 = __float128;

inline f128 abs_f128(f128 x) { return x < 0 ? -x : x; }

inline f128 sqrt_f128(f128 x) {
    if (x <= 0) return 0;
    double xd = static_cast<double>(x);
    f128 r = static_cast<f128>(std::sqrt(xd));
    if (r == 0) r = 1;
    // 4 Newton iterations give full 113-bit accuracy from 53-bit seed
    for (int i = 0; i < 4; ++i) {
        r = static_cast<f128>(0.5) * (r + x / r);
    }
    return r;
}

// ---------------------------------------------------------------------------
// Generic templated linear algebra helpers (work for double and __float128)
// ---------------------------------------------------------------------------

template <typename T>
inline T t_abs(T x) { return x < T(0) ? -x : x; }

template <typename T>
inline T t_sqrt(T x);

template <>
inline double t_sqrt<double>(double x) { return std::sqrt(x); }

template <>
inline f128 t_sqrt<f128>(f128 x) { return sqrt_f128(x); }

/*
 * Build J-adapted orthonormal basis Q of V_red (dimension 2n x (2n-4)).
 * Complex vectors w1 = sqrt(m), w2 = sqrt(m) * (x + i y) in C^n are Hermitian orthogonal
 * when center of mass is 0. We find a Hermitian orthonormal basis u_0, ..., u_{n-3} of
 * {w1, w2}^perp via modified Gram-Schmidt with reorthogonalization (pivoted for robustness),
 * then set real columns:
 *   col k         = Phi(u_k)       (k = 0..n-3)
 *   col (n-2) + k = Phi(i u_k) = J col k
 * so that Q^T Q = I_d and Q^T J Q = [[0, -I_{n-2}], [I_{n-2}, 0]] exactly!
 */
template <typename T>
bool build_reduced_basis(int n, const std::vector<T>& sqrt_m, const std::vector<T>& q,
                         std::vector<T>& Q_out) {
    const int k_dim = n - 2;
    const int d = 2 * k_dim;
    const int dim = 2 * n;
    Q_out.assign(dim * d, T(0));

    // Store complex vectors as pairs (re[0..n-1], im[0..n-1])
    auto h_dot_re = [n](const std::vector<T>& ar, const std::vector<T>& ai,
                        const std::vector<T>& br, const std::vector<T>& bi) -> T {
        // Re(<a, b>) = sum (ar*br + ai*bi)
        T s = 0;
        for (int j = 0; j < n; ++j) s += ar[j] * br[j] + ai[j] * bi[j];
        return s;
    };
    auto h_dot_im = [n](const std::vector<T>& ar, const std::vector<T>& ai,
                        const std::vector<T>& br, const std::vector<T>& bi) -> T {
        // Im(<a, b>) = sum (ar*bi - ai*br)  (conjugate linear in first argument)
        T s = 0;
        for (int j = 0; j < n; ++j) s += ar[j] * bi[j] - ai[j] * br[j];
        return s;
    };

    std::vector<std::vector<T>> br(n), bi(n);
    // First two basis vectors: normalized w1 and w2
    br[0] = sqrt_m;
    bi[0].assign(n, T(0));
    T n0 = t_sqrt(h_dot_re(br[0], bi[0], br[0], bi[0]));
    if (n0 <= T(0)) return false;
    for (int j = 0; j < n; ++j) br[0][j] /= n0;

    br[1].resize(n);
    bi[1].resize(n);
    for (int j = 0; j < n; ++j) {
        br[1][j] = sqrt_m[j] * q[2 * j];
        bi[1][j] = sqrt_m[j] * q[2 * j + 1];
    }
    // Re-orthogonalize w2 against w1 just in case
    for (int pass = 0; pass < 2; ++pass) {
        T dr = h_dot_re(br[0], bi[0], br[1], bi[1]);
        T di = h_dot_im(br[0], bi[0], br[1], bi[1]);
        for (int j = 0; j < n; ++j) {
            br[1][j] -= dr * br[0][j] - di * bi[0][j];
            bi[1][j] -= dr * bi[0][j] + di * br[0][j];
        }
    }
    T n1 = t_sqrt(h_dot_re(br[1], bi[1], br[1], bi[1]));
    if (n1 <= T(0)) return false;
    for (int j = 0; j < n; ++j) {
        br[1][j] /= n1;
        bi[1][j] /= n1;
    }

    // Greedily pick standard basis vectors e_idx with largest residual norm
    std::vector<bool> used(n, false);
    for (int v = 2; v < n; ++v) {
        int best_idx = -1;
        T best_norm2 = T(-1);
        std::vector<T> best_r(n), best_i(n);

        for (int cand = 0; cand < n; ++cand) {
            if (used[cand]) continue;
            std::vector<T> cr(n, T(0)), ci(n, T(0));
            cr[cand] = T(1);
            for (int pass = 0; pass < 2; ++pass) {
                for (int u = 0; u < v; ++u) {
                    T dr = h_dot_re(br[u], bi[u], cr, ci);
                    T di = h_dot_im(br[u], bi[u], cr, ci);
                    for (int j = 0; j < n; ++j) {
                        cr[j] -= dr * br[u][j] - di * bi[u][j];
                        ci[j] -= dr * bi[u][j] + di * br[u][j];
                    }
                }
            }
            T n2 = h_dot_re(cr, ci, cr, ci);
            if (n2 > best_norm2) {
                best_norm2 = n2;
                best_idx = cand;
                best_r = std::move(cr);
                best_i = std::move(ci);
            }
        }
        if (best_idx < 0 || best_norm2 <= T(1e-24)) return false;
        used[best_idx] = true;
        T inv_n = T(1) / t_sqrt(best_norm2);
        for (int j = 0; j < n; ++j) {
            best_r[j] *= inv_n;
            best_i[j] *= inv_n;
        }
        br[v] = std::move(best_r);
        bi[v] = std::move(best_i);
    }

    // Fill Q_out (row-major: dim rows x d cols)
    // col k = Phi(u_k) = (Re(u_k,0), Im(u_k,0), ...)
    // col k_dim + k = Phi(i u_k) = (-Im(u_k,0), Re(u_k,0), ...)
    for (int k = 0; k < k_dim; ++k) {
        const auto& ur = br[k + 2];
        const auto& ui = bi[k + 2];
        for (int j = 0; j < n; ++j) {
            Q_out[(2 * j) * d + k] = ur[j];
            Q_out[(2 * j + 1) * d + k] = ui[j];
            Q_out[(2 * j) * d + (k_dim + k)] = -ui[j];
            Q_out[(2 * j + 1) * d + (k_dim + k)] = ur[j];
        }
    }
    return true;
}

/*
 * Assemble mass-symmetrized H (2n x 2n) in precision T and compute tr(H), tr(H^2).
 */
template <typename T>
bool build_H(int n, const std::vector<T>& m_norm, const std::vector<T>& q_centered,
             T omega2, std::vector<T>& H_out, T& trH_out, T& trH2_out) {
    const int dim = 2 * n;
    std::vector<T> sqrt_m(n);
    for (int i = 0; i < n; ++i) sqrt_m[i] = t_sqrt(m_norm[i]);

    H_out.assign(dim * dim, T(0));
    T inv_w2 = T(1) / omega2;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            T dx = q_centered[2 * i] - q_centered[2 * j];
            T dy = q_centered[2 * i + 1] - q_centered[2 * j + 1];
            T r2 = dx * dx + dy * dy;
            T r = t_sqrt(r2);
            if (r <= T(0)) return false;
            T inv_r2 = T(1) / r2;
            T inv_w2_r3 = inv_w2 / (r2 * r);

            T p00 = (T(3) * dx * dx * inv_r2 - T(1)) * inv_w2_r3;
            T p01 = (T(3) * dx * dy * inv_r2) * inv_w2_r3;
            T p11 = (T(3) * dy * dy * inv_r2 - T(1)) * inv_w2_r3;

            T mi = m_norm[i], mj = m_norm[j];
            T sm = sqrt_m[i] * sqrt_m[j];

            H_out[(2 * i) * dim + (2 * i)] += mj * p00;
            H_out[(2 * i) * dim + (2 * i + 1)] += mj * p01;
            H_out[(2 * i + 1) * dim + (2 * i)] += mj * p01;
            H_out[(2 * i + 1) * dim + (2 * i + 1)] += mj * p11;

            H_out[(2 * j) * dim + (2 * j)] += mi * p00;
            H_out[(2 * j) * dim + (2 * j + 1)] += mi * p01;
            H_out[(2 * j + 1) * dim + (2 * j)] += mi * p01;
            H_out[(2 * j + 1) * dim + (2 * j + 1)] += mi * p11;

            H_out[(2 * i) * dim + (2 * j)] -= sm * p00;
            H_out[(2 * i) * dim + (2 * j + 1)] -= sm * p01;
            H_out[(2 * i + 1) * dim + (2 * j)] -= sm * p01;
            H_out[(2 * i + 1) * dim + (2 * j + 1)] -= sm * p11;

            H_out[(2 * j) * dim + (2 * i)] -= sm * p00;
            H_out[(2 * j) * dim + (2 * i + 1)] -= sm * p01;
            H_out[(2 * j + 1) * dim + (2 * i)] -= sm * p01;
            H_out[(2 * j + 1) * dim + (2 * i + 1)] -= sm * p11;
        }
    }

    T trH = 0, trH2 = 0;
    for (int i = 0; i < dim; ++i) {
        trH += H_out[i * dim + i];
        for (int j = 0; j < dim; ++j) {
            T v = H_out[i * dim + j];
            trH2 += v * v;
        }
    }
    trH_out = trH;
    trH2_out = trH2;
    return true;
}

/*
 * Project H onto V_red and assemble reduced A_red (2d x 2d) in precision T.
 */
template <typename T>
bool project_H_to_A_red(int n, const std::vector<T>& m_norm, const std::vector<T>& q_centered,
                        const std::vector<T>& H, std::vector<T>& A_red_out) {
    const int dim = 2 * n;
    const int k_dim = n - 2;
    const int d = 2 * k_dim;
    const int mA = 2 * d;

    std::vector<T> sqrt_m(n);
    for (int i = 0; i < n; ++i) sqrt_m[i] = t_sqrt(m_norm[i]);

    std::vector<T> Q;
    if (!build_reduced_basis<T>(n, sqrt_m, q_centered, Q)) return false;

    // HQ = H * Q (dim x d)
    std::vector<T> HQ(dim * d, T(0));
    for (int i = 0; i < dim; ++i) {
        for (int k = 0; k < dim; ++k) {
            T hik = H[i * dim + k];
            for (int j = 0; j < d; ++j) {
                HQ[i * d + j] += hik * Q[k * d + j];
            }
        }
    }
    // H_red = Q^T * HQ (d x d), symmetrized
    std::vector<T> H_red(d * d, T(0));
    for (int i = 0; i < d; ++i) {
        for (int j = i; j < d; ++j) {
            T s = 0;
            for (int k = 0; k < dim; ++k) s += Q[k * d + i] * HQ[k * d + j];
            H_red[i * d + j] = s;
            H_red[j * d + i] = s;
        }
    }

    // A_red = [[0, I_d], [I_d + H_red, -2 J_red]]
    // where J_red = [[0, -I_{k_dim}], [I_{k_dim}, 0]]
    // so -2 J_red = [[0, +2 I_{k_dim}], [-2 I_{k_dim}, 0]]
    A_red_out.assign(mA * mA, T(0));
    for (int i = 0; i < d; ++i) {
        A_red_out[i * mA + (d + i)] = T(1);
        for (int j = 0; j < d; ++j) {
            A_red_out[(d + i) * mA + j] = H_red[i * d + j] + (i == j ? T(1) : T(0));
        }
    }
    for (int k = 0; k < k_dim; ++k) {
        A_red_out[(d + k) * mA + (d + k_dim + k)] = T(2);
        A_red_out[(d + k_dim + k) * mA + (d + k)] = T(-2);
    }
    return true;
}

template <typename T>
bool build_A_red(int n, const std::vector<T>& m_norm, const std::vector<T>& q_centered,
                 T omega2, std::vector<T>& A_red_out, T& trH_out, T& trH2_out) {
    std::vector<T> H;
    if (!build_H<T>(n, m_norm, q_centered, omega2, H, trH_out, trH2_out)) return false;
    return project_H_to_A_red<T>(n, m_norm, q_centered, H, A_red_out);
}

// ---------------------------------------------------------------------------
// Householder reduction to upper Hessenberg form (in-place, templated T)
// ---------------------------------------------------------------------------
template <typename T>
void householder_hessenberg(int m, std::vector<T>& A) {
    for (int k = 0; k < m - 2; ++k) {
        T scale = 0;
        for (int i = k + 1; i < m; ++i) {
            T a = t_abs(A[i * m + k]);
            if (a > scale) scale = a;
        }
        if (scale == T(0)) continue;

        T norm2 = 0;
        for (int i = k + 1; i < m; ++i) {
            T v = A[i * m + k] / scale;
            norm2 += v * v;
        }
        T norm = t_sqrt(norm2);
        T x0 = A[(k + 1) * m + k] / scale;
        T alpha = (x0 >= T(0)) ? -norm : norm;
        T v0 = x0 - alpha;
        T beta = norm2 - x0 * x0 + v0 * v0; // = |v|^2
        if (beta == T(0)) continue;

        std::vector<T> v(m - k - 1);
        v[0] = v0;
        for (int i = k + 2; i < m; ++i) v[i - k - 1] = A[i * m + k] / scale;
        T tau = T(2) / beta;

        // Left multiply: A[k+1:m, k:m] -= tau * v * (v^T * A[k+1:m, k:m])
        for (int j = k; j < m; ++j) {
            T dot = 0;
            for (int i = k + 1; i < m; ++i) dot += v[i - k - 1] * A[i * m + j];
            dot *= tau;
            for (int i = k + 1; i < m; ++i) A[i * m + j] -= dot * v[i - k - 1];
        }
        // Right multiply: A[0:m, k+1:m] -= tau * (A[0:m, k+1:m] * v) * v^T
        for (int i = 0; i < m; ++i) {
            T dot = 0;
            for (int j = k + 1; j < m; ++j) dot += A[i * m + j] * v[j - k - 1];
            dot *= tau;
            for (int j = k + 1; j < m; ++j) A[i * m + j] -= dot * v[j - k - 1];
        }
        // Explicitly zero sub-subdiagonal entries
        for (int i = k + 2; i < m; ++i) A[i * m + k] = T(0);
    }
}

// ---------------------------------------------------------------------------
// EISPACK-style Francis double-shift QR on an upper Hessenberg double matrix
// Returns all m eigenvalues in eig_out; returns true on convergence.
// ---------------------------------------------------------------------------
inline bool hessenberg_qr_eigenvalues(int m, std::vector<double> H,
                                      std::vector<std::complex<double>>& eig_out) {
    eig_out.clear();
    if (m == 0) return true;

    // Matrix norm for deflation threshold
    double norm = 0.0;
    for (int i = 0; i < m; ++i) {
        int j0 = (i > 0) ? (i - 1) : 0;
        for (int j = j0; j < m; ++j) norm += std::abs(H[i * m + j]);
    }
    const double eps = std::numeric_limits<double>::epsilon();

    int nn = m - 1;
    int total_iter = 0;
    const int max_total_iter = 80 * m + 300;

    while (nn >= 0) {
        int iter = 0;
        while (true) {
            // Look for single small subdiagonal element
            int l = nn;
            while (l > 0) {
                double s = std::abs(H[(l - 1) * m + (l - 1)]) + std::abs(H[l * m + l]);
                if (s == 0.0) s = norm;
                if (std::abs(H[l * m + (l - 1)]) <= eps * s) {
                    H[l * m + (l - 1)] = 0.0;
                    break;
                }
                --l;
            }

            double x = H[nn * m + nn];
            if (l == nn) {
                // One real root found
                eig_out.emplace_back(x, 0.0);
                --nn;
                break;
            }

            double y = H[(nn - 1) * m + (nn - 1)];
            double w = H[nn * m + (nn - 1)] * H[(nn - 1) * m + nn];

            if (l == nn - 1) {
                // 2x2 block: two real or conjugate complex roots
                double p = 0.5 * (y - x);
                double q = p * p + w;
                double z = std::sqrt(std::abs(q));
                if (q >= 0.0) {
                    z = p + std::copysign(z, p);
                    eig_out.emplace_back(x + z, 0.0);
                    if (z != 0.0) {
                        eig_out.emplace_back(x - w / z, 0.0);
                    } else {
                        eig_out.emplace_back(x, 0.0);
                    }
                } else {
                    eig_out.emplace_back(x + p, z);
                    eig_out.emplace_back(x + p, -z);
                }
                nn -= 2;
                break;
            }

            if (++total_iter > max_total_iter) return false;
            ++iter;

            // Form shift
            if (iter == 10 || iter == 20 || (iter > 20 && iter % 10 == 0)) {
                double s = std::abs(H[nn * m + (nn - 1)]) + std::abs(H[(nn - 1) * m + (nn - 2)]);
                if (s == 0.0) s = norm;
                double sign = ((iter / 10) % 2 == 0) ? 1.0 : -1.0;
                x = 0.75 * sign * s;
                y = 0.75 * sign * s;
                w = -0.4375 * s * s;
            }

            // Look for two consecutive small subdiagonal elements
            double p = 0.0, q = 0.0, r = 0.0;
            int k_start = nn - 2;
            for (; k_start >= l; --k_start) {
                double z = H[k_start * m + k_start];
                double r1 = x - z;
                double s1 = y - z;
                p = (r1 * s1 - w) / H[(k_start + 1) * m + k_start] + H[k_start * m + (k_start + 1)];
                q = H[(k_start + 1) * m + (k_start + 1)] - z - r1 - s1;
                r = H[(k_start + 2) * m + (k_start + 1)];
                double s = std::abs(p) + std::abs(q) + std::abs(r);
                if (s == 0.0) continue;
                p /= s;
                q /= s;
                r /= s;
                if (k_start == l) break;
                double u = std::abs(H[k_start * m + (k_start - 1)]) * (std::abs(q) + std::abs(r));
                double v = std::abs(p) * (std::abs(H[(k_start - 1) * m + (k_start - 1)]) +
                                          std::abs(z) +
                                          std::abs(H[(k_start + 1) * m + (k_start + 1)]));
                if (u <= eps * v) break;
            }

            for (int i = k_start + 2; i <= nn; ++i) {
                H[i * m + (i - 2)] = 0.0;
                if (i != k_start + 2) H[i * m + (i - 3)] = 0.0;
            }

            // Double QR step involving rows l..nn and columns k_start..nn
            for (int k = k_start; k <= nn - 1; ++k) {
                bool notlast = (k != nn - 1);
                if (k != k_start) {
                    p = H[k * m + (k - 1)];
                    q = H[(k + 1) * m + (k - 1)];
                    r = notlast ? H[(k + 2) * m + (k - 1)] : 0.0;
                    double scale = std::abs(p) + std::abs(q) + std::abs(r);
                    if (scale == 0.0) continue;
                    p /= scale;
                    q /= scale;
                    r /= scale;
                }
                double s = std::copysign(std::sqrt(p * p + q * q + r * r), p);
                if (s == 0.0) continue;
                if (k != k_start) {
                    // Restore exact scaled value in column k-1 and zero sub-subdiagonals
                    double orig_scale = std::abs(H[k * m + (k - 1)]) +
                                        std::abs(H[(k + 1) * m + (k - 1)]) +
                                        (notlast ? std::abs(H[(k + 2) * m + (k - 1)]) : 0.0);
                    H[k * m + (k - 1)] = -s * orig_scale;
                    H[(k + 1) * m + (k - 1)] = 0.0;
                    if (notlast) H[(k + 2) * m + (k - 1)] = 0.0;
                } else if (l != k_start) {
                    H[k * m + (k - 1)] = -H[k * m + (k - 1)];
                }
                p += s;
                double x_h = p / s;
                double y_h = q / s;
                double z_h = r / s;
                q /= p;
                r /= p;

                // Row modification
                for (int j = k; j < m; ++j) {
                    double tmp = H[k * m + j] + q * H[(k + 1) * m + j];
                    if (notlast) {
                        tmp += r * H[(k + 2) * m + j];
                        H[(k + 2) * m + j] -= tmp * z_h;
                    }
                    H[(k + 1) * m + j] -= tmp * y_h;
                    H[k * m + j] -= tmp * x_h;
                }

                // Column modification
                int i_max = std::min(nn, k + 3);
                for (int i = 0; i <= i_max; ++i) {
                    double tmp = x_h * H[i * m + k] + y_h * H[i * m + (k + 1)];
                    if (notlast) {
                        tmp += z_h * H[i * m + (k + 2)];
                        H[i * m + (k + 2)] -= tmp * r;
                    }
                    H[i * m + (k + 1)] -= tmp * q;
                    H[i * m + k] -= tmp;
                }
            }
        }
    }
    return true;
}

/*
 * Compute characteristic polynomial det(lambda I - H) of an upper Hessenberg matrix H
 * of size m x m in __float128. Returns monic coeffs c[0..m] with p(lambda) = sum_{j=0}^m c[j] lambda^{m-j}.
 */
inline std::vector<f128> hessenberg_charpoly_f128(int m, const std::vector<f128>& H) {
    // Store polynomials in ascending power order: p[k][j] = coeff of lambda^j (deg k, monic)
    std::vector<std::vector<f128>> p(m + 1);
    p[0] = {f128(1)};
    for (int k = 1; k <= m; ++k) {
        p[k].assign(k + 1, f128(0));
        // (lambda - H[k-1, k-1]) * p[k-1]
        f128 diag = H[(k - 1) * m + (k - 1)];
        for (int j = 0; j < k; ++j) {
            p[k][j + 1] += p[k - 1][j];
            p[k][j] -= diag * p[k - 1][j];
        }
        // - sum_{i=1}^{k-1} H[i-1, k-1] * (prod_{t=i}^{k-1} H[t, t-1]) * p[i-1]
        f128 prod = f128(1);
        for (int i = k - 1; i >= 1; --i) {
            prod *= H[i * m + (i - 1)];
            f128 coeff = H[(i - 1) * m + (k - 1)] * prod;
            if (coeff != f128(0)) {
                for (int j = 0; j <= i - 1; ++j) {
                    p[k][j] -= coeff * p[i - 1][j];
                }
            }
        }
    }
    // Convert to descending order: c[0] = 1 (coeff of lambda^m), ..., c[m] (const term)
    std::vector<f128> c(m + 1);
    for (int j = 0; j <= m; ++j) c[j] = p[m][m - j];
    return c;
}

/*
 * Sturm sequence test on (-inf, 0] for monic polynomial P(mu) = sum_{j=0}^d c[j] mu^{d-j}
 * in __float128. Returns true iff P has d distinct strictly negative real roots.
 */
inline bool sturm_all_neg_distinct_f128(const std::vector<f128>& c) {
    const int d = static_cast<int>(c.size()) - 1;
    if (d <= 0) return true;
    // Constant term P(0) must be strictly positive (for monic P with all roots < 0)
    if (c[d] <= f128(1e-28)) return false;

    // Represent polynomials in descending order (p[0] = leading coeff)
    std::vector<std::vector<f128>> seq;
    seq.push_back(c);

    // Derivative P'(mu)
    std::vector<f128> dp(d);
    for (int i = 0; i < d; ++i) dp[i] = f128(d - i) * c[i];
    seq.push_back(dp);

    const f128 zero_tol = f128(1e-24);

    while (seq.back().size() > 1) {
        const auto& a = seq[seq.size() - 2];
        const auto& b = seq[seq.size() - 1];
        int deg_a = static_cast<int>(a.size()) - 1;
        int deg_b = static_cast<int>(b.size()) - 1;
        if (abs_f128(b[0]) <= zero_tol) return false;

        std::vector<f128> rem = a;
        for (int i = 0; i <= deg_a - deg_b; ++i) {
            f128 q = rem[i] / b[0];
            for (int j = 0; j <= deg_b; ++j) {
                rem[i + j] -= q * b[j];
            }
        }
        // Negate remainder and strip leading zeros
        int start = deg_a - deg_b + 1;
        f128 scale_a = 0;
        for (f128 v : a) if (abs_f128(v) > scale_a) scale_a = abs_f128(v);
        while (start < static_cast<int>(rem.size()) && abs_f128(rem[start]) <= zero_tol * scale_a) {
            ++start;
        }
        if (start >= static_cast<int>(rem.size())) {
            // Exact remainder zero => repeated root!
            return false;
        }
        std::vector<f128> nxt;
        f128 max_v = 0;
        for (int i = start; i < static_cast<int>(rem.size()); ++i) {
            f128 v = -rem[i];
            nxt.push_back(v);
            if (abs_f128(v) > max_v) max_v = abs_f128(v);
        }
        // Rescale by positive constant (preserves all signs!) to avoid overflow/underflow
        if (max_v > f128(0)) {
            for (f128& v : nxt) v /= max_v;
        }
        seq.push_back(std::move(nxt));
    }

    auto sign_changes = [](const std::vector<int>& signs) {
        int v = 0, prev = 0;
        for (int s : signs) {
            if (s == 0) continue;
            if (prev != 0 && s != prev) ++v;
            prev = s;
        }
        return v;
    };

    std::vector<int> s_neginf, s_zero;
    for (const auto& p : seq) {
        int deg = static_cast<int>(p.size()) - 1;
        f128 lc = p[0];
        f128 c0 = p.back();
        int slc = (lc > f128(0)) ? 1 : (lc < f128(0) ? -1 : 0);
        int sn = (deg % 2 == 0) ? slc : -slc;
        int sz = (c0 > f128(1e-26)) ? 1 : (c0 < f128(-1e-26) ? -1 : 0);
        s_neginf.push_back(sn);
        s_zero.push_back(sz);
    }

    int v_neg = sign_changes(s_neginf);
    int v_zero = sign_changes(s_zero);
    return (v_neg - v_zero) == d;
}

/*
 * Hermite matrix test in __float128:
 *   1. All coefficients c[1..d] > 0 (Descartes: no root >= 0 once all roots are real).
 *   2. Hermite matrix H_{ij} = s_{i+j} (0 <= i,j < d), computed from Newton power sums of P(mu),
 *      is strictly positive definite via Cholesky decomposition.
 */
inline bool hermite_all_neg_distinct_f128(const std::vector<f128>& c,
                                          double& min_pivot_out, double& min_coeff_out) {
    const int d = static_cast<int>(c.size()) - 1;
    min_pivot_out = 0.0;
    min_coeff_out = 0.0;
    if (d <= 0) return true;

    f128 mc = c[1];
    for (int k = 1; k <= d; ++k) {
        if (c[k] < mc) mc = c[k];
    }
    min_coeff_out = static_cast<double>(mc);
    if (mc <= f128(0)) return false;

    // Shift & scale mu = (B/2)*(x - 1) where B = c[1] > 0.
    // Whenever all roots of P(mu) are strictly negative, every root satisfies -B < mu_k < 0,
    // hence x_k = 2*mu_k/B + 1 lies strictly in (-1, 1), preventing all power-sum overflow!
    // In fact, using the tighter upper bound B_eff = sqrt(c[1]^2 - 2*c[2]) (which equals
    // sqrt(sum mu_k^2) > max |mu_k| when all roots are negative real) keeps x_k well spread in (-1, 1).
    f128 s2_est = c[1] * c[1] - (d >= 2 ? f128(2) * c[2] : f128(0));
    f128 B = (s2_est > f128(0)) ? sqrt_f128(s2_est) : c[1];
    if (B <= f128(0)) B = f128(1);
    f128 halfB = B * f128(0.5);

    // Form monic Q(x) = (2/B)^d * P(halfB * (x - 1)) in descending order qs[0..d]
    // First scale u = mu / halfB = x - 1: P_u(u) = sum_{k=0}^d (c[k] / halfB^k) u^{d-k}
    std::vector<f128> pu(d + 1, f128(1));
    f128 inv_hB = f128(1) / halfB;
    f128 pw = f128(1);
    for (int k = 1; k <= d; ++k) {
        pw *= inv_hB;
        pu[k] = c[k] * pw;
    }
    // Shift u = x - 1 via synthetic division (Taylor expansion of P_u around u = -1 -> x = 0):
    // P_u(x - 1) = sum_{j=0}^d a_j x^j
    std::vector<f128> work = pu; // descending powers of u
    std::vector<f128> qs(d + 1, f128(0)); // descending powers of x
    for (int j = 0; j <= d; ++j) {
        // Synthetic division by (u + 1) gives remainder = value at u = -1 = coeff of x^j
        for (int i = 1; i <= d - j; ++i) {
            work[i] -= work[i - 1];
        }
        qs[d - j] = work[d - j];
    }

    // Newton power sums s[0..2d-2] of Q(x), whose roots lie in (-1, 1)
    std::vector<f128> s(2 * d - 1, f128(0));
    s[0] = f128(d);
    for (int k = 1; k <= 2 * d - 2; ++k) {
        f128 acc = f128(0);
        int lim = std::min(k, d);
        for (int j = 1; j <= lim; ++j) {
            if (j < k) {
                acc -= qs[j] * s[k - j];
            } else {
                acc -= f128(k) * qs[k];
            }
        }
        s[k] = acc;
    }

    // Convert power sums s[k] = sum x_r^k to Chebyshev moments tau[m] = sum T_m(x_r)
    // Wait: for monomials -> Chebyshev directly via exact integer coeffs, or simply form
    // the Chebyshev-basis Hermite matrix directly! Actually, wait: let's compute the
    // power-sum vectors of T_m(C_Q) via 3-term recurrence on traces? Even simpler:
    // T_m(x) = sum c_{m,j} x^j loses precision if computed from monomials, whereas
    // on the companion matrix C_Q, U_0 = I, U_1 = C_Q, U_{m+1} = 2 C_Q U_m - U_{m-1}
    // computes tau[m] = tr(T_m(C_Q)) WITHOUT monomial ill-conditioning!
    // Wait: companion matrix entries are qs[1..d] which can be large if d is large;
    // since we already have qs with |x_k| < 1, check monomial Cholesky first!
    std::vector<f128> L(d * d, f128(0));
    f128 min_piv = f128(1e30);
    for (int i = 0; i < d; ++i) {
        for (int j = 0; j <= i; ++j) {
            f128 sum = s[i + j];
            for (int k = 0; k < j; ++k) sum -= L[i * d + k] * L[j * d + k];
            if (i == j) {
                if (sum < min_piv) min_piv = sum;
                if (sum <= f128(1e-28)) {
                    min_pivot_out = static_cast<double>(min_piv);
                    return false;
                }
                L[i * d + j] = sqrt_f128(sum);
            } else {
                L[i * d + j] = sum / L[j * d + j];
            }
        }
    }
    min_pivot_out = static_cast<double>(min_piv);
    return min_piv > f128(1e-28);
}

} // namespace detail

/*
 * Main entry point: evaluate central-configuration residual, reduced traces T2/T4,
 * exact reduced spectrum of A_red, and optional __float128 Sturm + Hermite certification.
 */
inline StabilityResult evaluate_stability(const std::vector<double>& m_in,
                                          const std::vector<double>& q_in,
                                          const StabilityOptions& opts = StabilityOptions{}) {
    StabilityResult res;
    const int n = static_cast<int>(m_in.size());
    if (n < 3 || static_cast<int>(q_in.size()) != 2 * n) return res;
    res.n = n;
    res.d = 2 * n - 4;

    double M_tot = 0.0, m_max = 0.0;
    for (int i = 0; i < n; ++i) {
        if (!(m_in[i] > 0.0) || !std::isfinite(m_in[i])) return res;
        if (!std::isfinite(q_in[2 * i]) || !std::isfinite(q_in[2 * i + 1])) return res;
        M_tot += m_in[i];
        if (m_in[i] > m_max) m_max = m_in[i];
    }
    if (M_tot <= m_max) return res;

    res.M_tot = M_tot;
    res.m_max = m_max;
    res.f_max = m_max / M_tot;
    res.R = m_max / (M_tot - m_max);

    // Normalize masses to sum = 1 and shift COM to origin
    std::vector<double> m(n);
    double cx = 0.0, cy = 0.0;
    for (int i = 0; i < n; ++i) {
        m[i] = m_in[i] / M_tot;
        cx += m[i] * q_in[2 * i];
        cy += m[i] * q_in[2 * i + 1];
    }
    std::vector<double> q(2 * n);
    double I = 0.0;
    for (int i = 0; i < n; ++i) {
        q[2 * i] = q_in[2 * i] - cx;
        q[2 * i + 1] = q_in[2 * i + 1] - cy;
        I += m[i] * (q[2 * i] * q[2 * i] + q[2 * i + 1] * q[2 * i + 1]);
    }
    if (!(I > 0.0) || !std::isfinite(I)) return res;

    // Potential U, forces, min_rij
    double U = 0.0;
    double min_r = std::numeric_limits<double>::infinity();
    std::vector<double> acc(2 * n, 0.0); // acc_i = sum_{j!=i} m_j (q_i - q_j) / r_{ij}^3
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            double dx = q[2 * i] - q[2 * j];
            double dy = q[2 * i + 1] - q[2 * j + 1];
            double r2 = dx * dx + dy * dy;
            double r = std::sqrt(r2);
            if (!(r > opts.min_dist)) return res;
            if (r < min_r) min_r = r;
            U += m[i] * m[j] / r;
            double inv_r3 = 1.0 / (r2 * r);
            acc[2 * i] += m[j] * dx * inv_r3;
            acc[2 * i + 1] += m[j] * dy * inv_r3;
            acc[2 * j] -= m[i] * dx * inv_r3;
            acc[2 * j + 1] -= m[i] * dy * inv_r3;
        }
    }
    double omega2 = U / I;
    if (!(omega2 > 0.0) || !std::isfinite(omega2)) return res;

    double cc_res = 0.0;
    double inv_w2 = 1.0 / omega2;
    for (int i = 0; i < n; ++i) {
        double rx = q[2 * i] - acc[2 * i] * inv_w2;
        double ry = q[2 * i + 1] - acc[2 * i + 1] * inv_w2;
        double rn = std::hypot(rx, ry);
        if (rn > cc_res) cc_res = rn;
    }

    res.I = I;
    res.U = U;
    res.omega2 = omega2;
    res.min_rij = min_r;
    res.cc_residual = cc_res;
    res.cc_residual_rel = cc_res / std::sqrt(I);
    res.valid = true;

    // Fast O(n^2) traces T2 and T4 before projecting onto V_red
    std::vector<double> H_mat;
    if (!detail::build_H<double>(n, m, q, omega2, H_mat, res.trH, res.trH2)) {
        res.valid = false;
        return res;
    }
    res.T2 = 2.0 * res.trH - 4.0 * n + 6.0;
    res.T4 = 2.0 * res.trH2 - 12.0 * res.trH + 4.0 * n - 6.0;
    res.trace_unstable = (res.T2 > 1e-11) || (res.T4 < -1e-11);

    if (opts.fast_trace_reject && res.trace_unstable) {
        res.eig_converged = true;
        res.spectrally_stable = false;
        res.linearly_stable = false;
        return res;
    }

    std::vector<double> A_red;
    if (!detail::project_H_to_A_red<double>(n, m, q, H_mat, A_red)) {
        res.valid = false;
        return res;
    }

    // Eigenvalues of A_red via Householder Hessenberg + Francis double-shift QR
    const int mA = 2 * res.d;
    std::vector<double> H_hess = A_red;
    detail::householder_hessenberg<double>(mA, H_hess);
    res.eig_converged = detail::hessenberg_qr_eigenvalues(mA, std::move(H_hess), res.eigvals);

    if (res.eig_converged && static_cast<int>(res.eigvals.size()) == mA) {
        double max_re = 0.0;
        double min_im = std::numeric_limits<double>::infinity();
        for (const auto& ev : res.eigvals) {
            max_re = std::max(max_re, std::abs(ev.real()));
            min_im = std::min(min_im, std::abs(ev.imag()));
        }
        double min_gap = std::numeric_limits<double>::infinity();
        for (int i = 0; i < mA; ++i) {
            for (int j = i + 1; j < mA; ++j) {
                double g = std::abs(res.eigvals[i] - res.eigvals[j]);
                if (g < min_gap) min_gap = g;
            }
        }
        res.max_real_part = max_re;
        res.min_imag_part = min_im;
        res.min_eig_gap = min_gap;
        res.spectrally_stable = (max_re <= opts.tol_re);
        res.linearly_stable = res.spectrally_stable &&
                              (min_gap >= opts.tol_gap) &&
                              (min_im >= opts.tol_im);
    }

    // Optional __float128 polynomial P(mu) + Sturm + Hermite check
    if (opts.compute_sturm) {
        using f128 = detail::f128;
        std::vector<f128> m_q(n), q_q(2 * n);
        f128 M_q = 0;
        for (int i = 0; i < n; ++i) M_q += static_cast<f128>(m_in[i]);
        f128 cx_q = 0, cy_q = 0;
        for (int i = 0; i < n; ++i) {
            m_q[i] = static_cast<f128>(m_in[i]) / M_q;
            cx_q += m_q[i] * static_cast<f128>(q_in[2 * i]);
            cy_q += m_q[i] * static_cast<f128>(q_in[2 * i + 1]);
        }
        f128 I_q = 0;
        for (int i = 0; i < n; ++i) {
            q_q[2 * i] = static_cast<f128>(q_in[2 * i]) - cx_q;
            q_q[2 * i + 1] = static_cast<f128>(q_in[2 * i + 1]) - cy_q;
            I_q += m_q[i] * (q_q[2 * i] * q_q[2 * i] + q_q[2 * i + 1] * q_q[2 * i + 1]);
        }
        f128 U_q = 0;
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                f128 dx = q_q[2 * i] - q_q[2 * j];
                f128 dy = q_q[2 * i + 1] - q_q[2 * j + 1];
                U_q += m_q[i] * m_q[j] / detail::sqrt_f128(dx * dx + dy * dy);
            }
        }
        f128 w2_q = U_q / I_q;
        std::vector<f128> A_q;
        f128 trH_q = 0, trH2_q = 0;
        if (detail::build_A_red<f128>(n, m_q, q_q, w2_q, A_q, trH_q, trH2_q)) {
            detail::householder_hessenberg<f128>(mA, A_q);
            std::vector<f128> char_lam = detail::hessenberg_charpoly_f128(mA, A_q);
            // Extract P(mu) from even powers and measure odd-power error
            f128 max_odd = 0;
            std::vector<f128> poly_q(res.d + 1);
            res.poly_P.resize(res.d + 1);
            for (int k = 0; k <= res.d; ++k) {
                poly_q[k] = char_lam[2 * k];
                res.poly_P[k] = static_cast<double>(poly_q[k]);
            }
            for (int k = 0; k < res.d; ++k) {
                f128 ov = detail::abs_f128(char_lam[2 * k + 1]);
                if (ov > max_odd) max_odd = ov;
            }
            res.poly_odd_err = static_cast<double>(max_odd);
            res.sturm_ran = true;
            res.sturm_stable = detail::sturm_all_neg_distinct_f128(poly_q);
            res.hermite_stable = detail::hermite_all_neg_distinct_f128(
                poly_q, res.min_hermite_pivot, res.min_poly_coeff);
        }
    }

    return res;
}

} // namespace moeckel
