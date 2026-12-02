#!/usr/bin/env python3
"""Exact stdlib verification script for FORM-20696:
Yeleyko & Yarova (2025) Open Problems on Regularized (Ridge, Lasso, Elastic-Net)
Mixtures of Multiple Regression Equations.

Uses exact rational arithmetic (fractions.Fraction) and pure Python stdlib only.
"""

from fractions import Fraction
import math


def mat_mul_vec(X, v):
    return [sum(X[i][j] * v[j] for j in range(len(v))) for i in range(len(X))]


def mat_T(X):
    n, m = len(X), len(X[0])
    return [[X[i][j] for i in range(n)] for j in range(m)]


def mat_mul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(c)] for i in range(r)]


def sq_norm(v):
    return sum(x * x for x in v)


def l1_norm(v):
    return sum(abs(x) for x in v)


def elastic_net_obj(X, y, lam1, lam2, beta):
    xb = mat_mul_vec(X, beta)
    res = [y[i] - xb[i] for i in range(len(y))]
    return Fraction(1, 2) * sq_norm(res) + lam1 * l1_norm(beta) + (lam2 / 2) * sq_norm(beta)


def smooth_grad(X, y, lam2, beta):
    xb = mat_mul_vec(X, beta)
    diff = [xb[i] - y[i] for i in range(len(y))]
    xtd = mat_mul_vec(mat_T(X), diff)
    return [xtd[j] + lam2 * beta[j] for j in range(len(beta))]


def check_kkt(X, y, lam1, lam2, beta):
    g = smooth_grad(X, y, lam2, beta)
    for bj, gj in zip(beta, g):
        if bj > 0:
            assert gj + lam1 == 0, f"KKT failed for bj>0: {gj} + {lam1} != 0"
        elif bj < 0:
            assert gj - lam1 == 0, f"KKT failed for bj<0: {gj} - {lam1} != 0"
        else:
            assert abs(gj) <= lam1, f"KKT failed for bj=0: |{gj}| > {lam1}"


def solve_linear_exact(A, b):
    """Exact Gaussian elimination over Q."""
    m = len(A)
    M = [list(A[i]) + [b[i]] for i in range(m)]
    for col in range(m):
        piv = next(r for r in range(col, m) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(m):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][c] - fac * M[col][c] for c in range(m + 1)]
    return [M[i][m] for i in range(m)]


def ridge_est(X, lam2, y):
    m = len(X[0])
    Xt = mat_T(X)
    G = mat_mul(Xt, X)
    for j in range(m):
        G[j][j] += lam2
    rhs = mat_mul_vec(Xt, y)
    return solve_linear_exact(G, rhs)


def soft_thresh(tau, z):
    if z > tau:
        return z - tau
    if z < -tau:
        return z + tau
    return Fraction(0)


def verify_yeleyko_yarova_audit():
    p = [Fraction(50, 100), Fraction(30, 100), Fraction(20, 100)]
    assert sum(p) == 1
    var_eps = sum(pr * pr for pr in p)
    assert var_eps == Fraction(19, 50)
    assert Fraction(1, 3) <= var_eps < 1

    # Y1 = -240 + 2.7 X1 + 9.45 X2
    # Y2 = 239.45 + 0.096 X2 - 1.586 X3 - 0.97 X4
    # Y3 = 6.98 - 0.024 X4 + 0.94 X5 + 0.11 X6
    betas = [
        [Fraction(-240), Fraction(27, 10), Fraction(945, 100), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(23945, 100), Fraction(0), Fraction(96, 1000), Fraction(-1586, 1000), Fraction(-97, 100), Fraction(0), Fraction(0)],
        [Fraction(698, 100), Fraction(0), Fraction(0), Fraction(0), Fraction(-24, 1000), Fraction(94, 100), Fraction(11, 100)],
    ]
    mix = [sum(p[r] * betas[r][j] for r in range(3)) for j in range(7)]
    expected = [
        Fraction(-46769, 1000),
        Fraction(27, 20),       # +1.35 (paper p. 224 erroneously printed -1.35!)
        Fraction(47538, 10000),
        Fraction(-4758, 10000),
        Fraction(-2958, 10000),
        Fraction(188, 1000),
        Fraction(22, 1000),
    ]
    assert mix == expected, f"Mismatch: {mix} != {expected}"
    assert mix[1] == Fraction(27, 20) and mix[1] != Fraction(-27, 20)
    print(f"[PASS] Yeleyko-Yarova (2025) benchmark audit: Var(eps)={var_eps}={float(var_eps):.2f}<1, b1=+{float(mix[1]):.2f} (not -1.35)")


def verify_ridge_commutativity_and_heterogeneous_noncommutativity():
    # Common non-orthogonal 3x2 design: exact commutativity of Ridge with convex mixing
    X = [
        [Fraction(1), Fraction(2)],
        [Fraction(2), Fraction(1)],
        [Fraction(1), Fraction(-1)],
    ]
    ys = [
        [Fraction(3), Fraction(1), Fraction(2)],
        [Fraction(-1), Fraction(4), Fraction(0)],
        [Fraction(2), Fraction(-2), Fraction(5)],
    ]
    p = [Fraction(1, 2), Fraction(3, 10), Fraction(1, 5)]
    lam2 = Fraction(3, 2)
    b_reg = [ridge_est(X, lam2, y) for y in ys]
    for y, b in zip(ys, b_reg):
        check_kkt(X, y, Fraction(0), lam2, b)
    b_mix = [sum(p[r] * b_reg[r][j] for r in range(3)) for j in range(2)]
    y_mix = [sum(p[r] * ys[r][i] for r in range(3)) for i in range(3)]
    b_pool = ridge_est(X, lam2, y_mix)
    assert b_mix == b_pool, f"Ridge common-design commutativity failed: {b_mix} vs {b_pool}"

    # Heterogeneous Gram matrices: strict non-commutativity (13/20 != 5/7)
    X1, X2 = [[Fraction(1)]], [[Fraction(2)]]
    y1, y2 = [Fraction(1)], [Fraction(2)]
    b1 = ridge_est(X1, Fraction(1), y1)
    b2 = ridge_est(X2, Fraction(1), y2)
    assert b1 == [Fraction(1, 2)] and b2 == [Fraction(4, 5)]
    mix_val = Fraction(1, 2) * b1[0] + Fraction(1, 2) * b2[0]
    pool_val = Fraction(5, 7)
    assert mix_val == Fraction(13, 20) and mix_val != pool_val
    print(f"[PASS] Ridge commutativity (shared X) & non-commutativity (heterogeneous X: {mix_val} != {pool_val})")


def verify_lasso_elastic_net_witnesses():
    # Lasso non-commutativity: X=[1], y1=3, y2=-1, lam1=2, lam2=0 -> mix=1/2 != pool=0
    X = [[Fraction(1)]]
    y1, y2 = [Fraction(3)], [Fraction(-1)]
    ym = [Fraction(1)]
    b1 = [soft_thresh(Fraction(2), Fraction(3))]
    b2 = [soft_thresh(Fraction(2), Fraction(-1))]
    bp = [soft_thresh(Fraction(2), Fraction(1))]
    check_kkt(X, y1, Fraction(2), Fraction(0), b1)
    check_kkt(X, y2, Fraction(2), Fraction(0), b2)
    check_kkt(X, ym, Fraction(2), Fraction(0), bp)
    bmix = Fraction(1, 2) * b1[0] + Fraction(1, 2) * b2[0]
    assert bmix == Fraction(1, 2) and bp == [Fraction(0)] and bmix != bp[0]

    # Elastic-Net non-commutativity: lam1=2, lam2=1 -> mix=1/4 != pool=0
    be1 = [soft_thresh(Fraction(2), Fraction(3)) / 2]
    be2 = [soft_thresh(Fraction(2), Fraction(-1)) / 2]
    bep = [soft_thresh(Fraction(2), Fraction(1)) / 2]
    check_kkt(X, y1, Fraction(2), Fraction(1), be1)
    check_kkt(X, y2, Fraction(2), Fraction(1), be2)
    check_kkt(X, ym, Fraction(2), Fraction(1), bep)
    bemix = Fraction(1, 2) * be1[0] + Fraction(1, 2) * be2[0]
    assert bemix == Fraction(1, 4) and bep == [Fraction(0)] and bemix != bep[0]

    # Collinear Lasso non-uniqueness vs Elastic-Net uniqueness
    Xc = [[Fraction(1), Fraction(1)]]
    yc = [Fraction(2)]
    for num in range(11):
        th = Fraction(num, 10)
        b_th = [th, 1 - th]
        check_kkt(Xc, yc, Fraction(1), Fraction(0), b_th)
        assert elastic_net_obj(Xc, yc, Fraction(1), Fraction(0), b_th) == Fraction(3, 2)
    b_en = [Fraction(1, 3), Fraction(1, 3)]
    check_kkt(Xc, yc, Fraction(1), Fraction(1), b_en)
    for d1 in [Fraction(-1, 5), Fraction(0), Fraction(1, 5)]:
        for d2 in [Fraction(-1, 5), Fraction(0), Fraction(1, 5)]:
            if d1 == 0 and d2 == 0:
                continue
            cand = [b_en[0] + d1, b_en[1] + d2]
            diff = elastic_net_obj(Xc, yc, Fraction(1), Fraction(1), cand) - elastic_net_obj(Xc, yc, Fraction(1), Fraction(1), b_en)
            assert diff > 0
    print("[PASS] Lasso/Elastic-Net non-commutativity & collinear uniqueness separation verified exactly")


def verify_grouping_and_mse_dominance():
    # Zou-Hastie grouping bound on correlated columns X = [[1, 1], [1, 1.1]]
    X = [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(11, 10)]]
    y = [Fraction(4), Fraction(5)]
    lam1, lam2 = Fraction(1, 2), Fraction(1)
    # Solve active positive-sign system: (X^T X + lam2 I) beta = X^T y - lam1 * [1, 1]
    Xt = mat_T(X)
    G = mat_mul(Xt, X)
    G[0][0] += lam2
    G[1][1] += lam2
    rhs = [mat_mul_vec(Xt, y)[j] - lam1 for j in range(2)]
    b = solve_linear_exact(G, rhs)
    assert b[0] > 0 and b[1] > 0
    check_kkt(X, y, lam1, lam2, b)
    lhs = abs(float(b[0] - b[1]))
    col_dist = math.sqrt(float(sum((X[i][0] - X[i][1]) ** 2 for i in range(2))))
    rhs_bound = (1.0 / float(lam2)) * math.sqrt(float(sq_norm(y))) * col_dist
    assert lhs <= rhs_bound + 1e-15

    # Hoerl-Kennard MSE dominance for 3-regime orthogonal mixture
    p = [Fraction(1, 2), Fraction(3, 10), Fraction(1, 5)]
    c = [Fraction(2), Fraction(3), Fraction(5)]
    bstar = [[Fraction(3), Fraction(-2)], [Fraction(-1), Fraction(4)], [Fraction(2), Fraction(1)]]
    sigma_sq = Fraction(1)
    m = 2

    def mse(l2):
        bias = sum(
            (sum(p[r] * (l2 / (c[r] + l2)) * bstar[r][j] for r in range(3))) ** 2
            for j in range(m)
        )
        var = sum((p[r] ** 2) * m * sigma_sq * (c[r] / ((c[r] + l2) ** 2)) for r in range(3))
        return bias + var

    V1 = sum((p[r] ** 2) * m * sigma_sq / (2 * c[r] ** 2) for r in range(3))
    B2 = sum((sum(p[r] * abs(bstar[r][j]) / c[r] for r in range(3))) ** 2 for j in range(m))
    lam_star = min(min(c), V1 / (B2 + 1))
    assert lam_star > 0
    mse0 = mse(Fraction(0))
    for k in range(1, 20):
        l2 = lam_star * Fraction(k, 20)
        assert mse(l2) < mse0, f"MSE dominance failed at l2={l2}"
    print(f"[PASS] Zou-Hastie grouping ({lhs:.4f} <= {rhs_bound:.4f}) & Hoerl-Kennard MSE dominance (lam*={float(lam_star):.4f}, MSE(0)={float(mse0):.5f} > MSE(lam*/2)={float(mse(lam_star/2)):.5f})")


if __name__ == "__main__":
    verify_yeleyko_yarova_audit()
    verify_ridge_commutativity_and_heterogeneous_noncommutativity()
    verify_lasso_elastic_net_witnesses()
    verify_grouping_and_mse_dominance()
    print("ALL FORM-20696 CHECKS PASSED EXACTLY.")
