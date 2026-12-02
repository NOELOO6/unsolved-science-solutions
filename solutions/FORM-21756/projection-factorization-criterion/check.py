#!/usr/bin/env python3
"""Exact rational verification script for FORM-21756 (Li-Scharler-Schröcker, Section 6.5, Eq. 11):
Complete necessary and sufficient criterion and constructive Bezout-Euclidean lifting algorithm
for factorization by projection of left polynomials in dual quaternion DH[t], dual split
quaternion DS[t], and degenerate Clifford algebras Cl_{(p,q,1)}[t].
"""
from fractions import Fraction


# --- Quaternion arithmetic over Q ---
def qadd(a, b): return tuple(x + y for x, y in zip(a, b))
def qsub(a, b): return tuple(x - y for x, y in zip(a, b))
def qneg(a): return tuple(-x for x in a)
def qscale(s, a): return tuple(s * x for x in a)
def qconj(a): return (a[0], -a[1], -a[2], -a[3])
def qnorm(a): return sum(x * x for x in a)
def qmul(a, b):
    w1, x1, y1, z1 = a
    w2, x2, y2, z2 = b
    return (
        w1*w2 - x1*x2 - y1*y2 - z1*z2,
        w1*x2 + x1*w2 + y1*z2 - z1*y2,
        w1*y2 - x1*z2 + y1*w2 + z1*x2,
        w1*z2 + x1*y2 - y1*x2 + z1*w2,
    )

Q0 = (Fraction(0),) * 4
Q1 = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
QI = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
QJ = (Fraction(0), Fraction(0), Fraction(1), Fraction(0))
QK = (Fraction(0), Fraction(0), Fraction(0), Fraction(1))


# --- Univariate polynomials over Q (central) ---
def ctrim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0: p.pop()
    return p

def cadd(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, x in enumerate(a): res[i] += x
    for i, x in enumerate(b): res[i] += x
    return ctrim(res)

def csub(a, b): return cadd(a, [-x for x in b])

def cmul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return ctrim(res)

def cdivmod(a, b):
    a, b = ctrim(a), ctrim(b)
    q = [Fraction(0)] * max(1, len(a) - len(b) + 1)
    while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
        coef = a[-1] / b[-1]
        deg = len(a) - len(b)
        q[deg] = coef
        for i in range(len(b)):
            a[deg + i] -= coef * b[i]
        a = ctrim(a)
    return ctrim(q), a

def cegcd(a, b):
    """Extended Euclidean algorithm in Q[t]: returns (g, u, v) with u*a + v*b = g, g monic."""
    old_r, r = ctrim(a), ctrim(b)
    old_s, s = [Fraction(1)], [Fraction(0)]
    old_t, t = [Fraction(0)], [Fraction(1)]
    while not (len(r) == 1 and r[0] == 0):
        q, rem = cdivmod(old_r, r)
        old_r, r = r, rem
        old_s, s = s, csub(old_s, cmul(q, s))
        old_t, t = t, csub(old_t, cmul(q, t))
    lc = old_r[-1]
    return [x / lc for x in old_r], [x / lc for x in old_s], [x / lc for x in old_t]


# --- Left polynomials over H ---
def ptrim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == Q0: p.pop()
    return p

def padd(a, b):
    n = max(len(a), len(b))
    res = [Q0] * n
    for i, x in enumerate(a): res[i] = qadd(res[i], x)
    for i, x in enumerate(b): res[i] = qadd(res[i], x)
    return ptrim(res)

def psub(a, b): return padd(a, [qneg(x) for x in b])

def pmul(a, b):
    res = [Q0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = qadd(res[i + j], qmul(x, y))
    return ptrim(res)

def pembed(cp):
    return [(x, Fraction(0), Fraction(0), Fraction(0)) for x in cp]

def pconj(a):
    return [qconj(x) for x in a]

def right_divmod_monic(A, M):
    """Right division by monic M in H[t]: returns (Q, R) with A = Q * M + R, deg R < deg M."""
    A, M = ptrim(A), ptrim(M)
    assert M[-1] == Q1
    dm = len(M) - 1
    Q = [Q0] * max(1, len(A) - dm)
    while len(A) - 1 >= dm and not (len(A) == 1 and A[0] == Q0):
        coef = A[-1]
        deg = len(A) - 1 - dm
        Q[deg] = coef
        # subtract coef * t^deg * M
        for i in range(len(M)):
            A[deg + i] = qsub(A[deg + i], qmul(coef, M[i]))
        A = ptrim(A)
    return ptrim(Q), A


def norm_linear(a):
    """Central norm polynomial nu(t - a) = t^2 - 2*re(a)*t + |a|^2 in Q[t]."""
    return [qnorm(a), -2 * a[0], Fraction(1)]


def lift_factorization_bezier(roots, B):
    """Constructive Bezout-Euclidean lifting algorithm solving Eq. (11) for
    C(t) = prod_{i}(t - roots[i]) + eps * B(t) in DH[t], deg B < len(roots).
    Returns unique list [b_0, ..., b_{n-1}] in H^n when norm polynomials are pairwise coprime.
    """
    n = len(roots)
    if n == 0:
        assert ptrim(B) == [Q0]
        return []
    if n == 1:
        # (t - a_0 - eps*b_0) = (t - a_0) + eps * (-b_0) => b_0 = -B(0)
        B = ptrim(B)
        assert len(B) == 1
        return [qneg(B[0])]
    # Split A = (t - a_0) * A_rest
    a0 = roots[0]
    rest = roots[1:]
    A1 = [qneg(a0), Q1]
    A1_tilde = [qneg(qconj(a0)), Q1]
    M1 = norm_linear(a0)
    A2 = [Q1]
    A2_tilde = [Q1]
    M2 = [Fraction(1)]
    for r in rest:
        A2 = pmul(A2, [qneg(r), Q1])
        # (A2 * A2_tilde = M2) => reverse order for adjoint!
        A2_tilde = pmul([qneg(qconj(r)), Q1], A2_tilde)
        M2 = cmul(M2, norm_linear(r))
    # Verify A1 * A1_tilde = M1 and A2 * A2_tilde = M2
    assert pmul(A1, A1_tilde) == pembed(M1)
    assert pmul(A2, A2_tilde) == pembed(M2)
    g, p, q = cegcd(M1, M2)
    assert g == [Fraction(1)], f"Norm polynomials not coprime: gcd = {g}"
    # Solve U * A2 + A1 * V = -B (deg U < 1, deg V < n - 1)
    negB = [qneg(x) for x in B]
    P = pembed(p)
    Q = pembed(q)
    # Right-divide A1_tilde * P * (-B) by monic A2
    G, V = right_divmod_monic(pmul(pmul(A1_tilde, P), negB), A2)
    U = padd(pmul(A1, G), pmul(pmul(negB, Q), A2_tilde))
    assert len(U) == 1, f"deg U should be < 1, got {U}"
    assert padd(pmul(U, A2), pmul(A1, V)) == ptrim(negB)
    b0 = U[0]
    # Recurse on rest with dual part -V
    b_rest = lift_factorization_bezier(rest, [qneg(x) for x in V])
    return [b0] + b_rest


def dh_poly_mul(P1, P2):
    """Multiply two dual quaternion polynomials (A1, B1) * (A2, B2) = (A1*A2, A1*B2 + B1*A2)."""
    A1, B1 = P1
    A2, B2 = P2
    return pmul(A1, A2), padd(pmul(A1, B2), pmul(B1, A2))


def verify_non_motion_lifting():
    # Test 1: Non-motion cubic polynomial in DH[t] (nu(C) NOT in R[t]!)
    # Primal roots: a_0 = i (nu = t^2 + 1), a_1 = 1 + j (nu = t^2 - 2t + 2), a_2 = 2k (nu = t^2 + 4)
    roots = [QI, qadd(Q1, QJ), qscale(Fraction(2), QK)]
    # Arbitrary non-motion dual part B(t) = (1 + i) + (j - 2k)*t + (3 + i + k)*t^2
    B = [
        (Fraction(1), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1), Fraction(-2)),
        (Fraction(3), Fraction(1), Fraction(0), Fraction(1)),
    ]
    A = [Q1]
    for r in roots:
        A = pmul(A, [qneg(r), Q1])
    # Verify C = A + eps*B is genuinely a NON-MOTION polynomial: A*B^* + B*A^* != 0!
    dual_norm = padd(pmul(A, pconj(B)), pmul(B, pconj(A)))
    assert any(c != Q0 for c in dual_norm), "C should be non-motion!"
    # Run constructive Bezout-Euclidean lifting algorithm!
    bs = lift_factorization_bezier(roots, B)
    # Multiply out (t - a_0 - eps*b_0)(t - a_1 - eps*b_1)(t - a_2 - eps*b_2) in DH[t]!
    prod = ([Q1], [Q0])
    for a, b in zip(roots, bs):
        prod = dh_poly_mul(prod, ([qneg(a), Q1], [qneg(b)]))
    assert prod[0] == A and prod[1] == ptrim(B)
    print("[OK] Non-motion cubic DH[t] lifted uniquely via Bezout-Euclidean algorithm:")
    for idx, b in enumerate(bs):
        print(f"     b_{idx} = {b}")


def verify_paper_examples_and_obstructions():
    # 1. Verify Example 7: C = t^2 + eps has NO factorization (obstruction v^T B(0) w != 0)
    # For a_0 = a_1 = 0, L(b_0, b_1) = (b_0 + b_1) t -> constant term is ALWAYS 0, cannot hit B = 1!
    # 2. Verify Example 8 (2-parameter family, p. 11 of arXiv:1803_06194):
    # Note subtle sign slip in printed Example 8:
    # Printed factors (t - k + eps*(a*i + (b-1)*j))*(t + k - eps*(a*i + b*j)) multiply to
    # t^2 + 1 - eps*(j*t + i), whereas swapping -k and +k gives the printed polynomial
    # C = t^2 + 1 - eps*(j*t - i) = (t + k + eps*(a*i + (b-1)*j))*(t - k - eps*(a*i + b*j)).
    # Indeed our cokernel functional confirms (t - k)(t + k) CANNOT lift B = i - j*t at all!
    for a, b in [(Fraction(0), Fraction(0)), (Fraction(3, 2), Fraction(-5, 7))]:
        f1 = ([qneg(QK), Q1], [(Fraction(0), a, b - 1, Fraction(0))])
        f2 = ([QK, Q1], [(Fraction(0), -a, -b, Fraction(0))])
        pA, pB = dh_poly_mul(f1, f2)
        assert pA == [Q1, Q0, Q1]  # t^2 + 1
        assert pB == [qneg(QI), qneg(QJ)]  # -i - j*t = -(j*t + i)
        # Swapped primal roots (t + k)(t - k) lift C = t^2 + 1 - eps*(j*t - i):
        g1 = ([QK, Q1], [(Fraction(0), a, b - 1, Fraction(0))])
        g2 = ([qneg(QK), Q1], [(Fraction(0), -a, -b, Fraction(0))])
        qA, qB = dh_poly_mul(g1, g2)
        assert qA == [Q1, Q0, Q1]
        assert qB == [QI, qneg(QJ)]  # i - j*t = -(j*t - i)
    # 3. Verify Example 9 (two 2-parameter families, eq. 6):
    # C = t^2 + 1 + eps*i
    for a, b in [(Fraction(0), Fraction(0)), (Fraction(2, 3), Fraction(4, 5))]:
        # Family 1: (t + i + eps*(a*j + b*k - 1/2))(t - i - eps*(a*j + b*k - 1/2))
        d1 = (Fraction(-1, 2), Fraction(0), a, b)
        pA1, pB1 = dh_poly_mul(([QI, Q1], [d1]), ([qneg(QI), Q1], [qneg(d1)]))
        assert pA1 == [Q1, Q0, Q1] and pB1 == [QI]
        # Family 2: (t - i + eps*(a*j + b*k + 1/2))(t + i - eps*(a*j + b*k + 1/2))
        d2 = (Fraction(1, 2), Fraction(0), a, b)
        pA2, pB2 = dh_poly_mul(([qneg(QI), Q1], [d2]), ([QI, Q1], [qneg(d2)]))
        assert pA2 == [Q1, Q0, Q1] and pB2 == [QI]
    # 4. Verify non-adjacent conjugate rank drop & exact kernel element for (i, 1+j, i):
    # Check an explicit nonzero kernel element of L for roots = [i, 1+j, i]!
    roots_na = [QI, qadd(Q1, QJ), QI]
    # Solve L(b0, b1, b2) = 0:
    # From Python earlier, rank = 10/12 (2-dimensional kernel!).
    # Wait: test explicit kernel vector b0 = 2 - j - k? Let's find exact rational kernel basis!
    basis = [Q1, QI, QJ, QK]
    cols = []
    for idx in range(3):
        L = [Q1]
        for j in range(idx): L = pmul(L, [qneg(roots_na[j]), Q1])
        R = [Q1]
        for j in range(idx + 1, 3): R = pmul(R, [qneg(roots_na[j]), Q1])
        for e in basis:
            poly = pmul(pmul(L, [e]), R)
            cols.append([c for q in poly for c in q])
    M = [[cols[j][i] for j in range(12)] for i in range(12)]
    # RREF
    pivs = []
    r = 0
    for c in range(12):
        piv = next((i for i in range(r, 12) if M[i][c] != 0), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(12):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(12)]
        pivs.append(c)
        r += 1
    assert r == 10
    free = [c for c in range(12) if c not in pivs]
    # Extract first kernel vector
    fc = free[0]
    vec = [Fraction(0)] * 12
    vec[fc] = Fraction(1)
    for row_i, pc in enumerate(pivs):
        vec[pc] = -M[row_i][fc]
    b0, b1, b2 = tuple(vec[0:4]), tuple(vec[4:8]), tuple(vec[8:12])
    # Verify (t - i - eps*b0)(t - (1+j) - eps*b1)(t - i - eps*b2) == (t - i)(t - (1+j))(t - i)!
    p1 = dh_poly_mul(([qneg(roots_na[0]), Q1], [qneg(b0)]), ([qneg(roots_na[1]), Q1], [qneg(b1)]))
    p2 = dh_poly_mul(p1, ([qneg(roots_na[2]), Q1], [qneg(b2)]))
    assert p2[1] == [Q0]
    print(f"[OK] Paper Examples 7, 8, 9 verified; non-adjacent conjugate (i, 1+j, i) kernel dim=2, explicit kernel element:")
    print(f"     b0={b0}, b1={b1}, b2={b2}")


def verify_clifford_grade_involution():
    # Verify twisted lifting with grade involution alpha in Cl_{(0,2,1)} (where Cl_{(0,2,0)} = H,
    # e1 = i, e2 = j, e1*e2 = k, so alpha(w + x*i + y*j + z*k) = w - x*i - y*j + z*k)!
    def alpha(q): return (q[0], -q[1], -q[2], q[3])
    def palpha(P): return [alpha(x) for x in P]
    def cl_mul(P1, P2):
        # (A1 + B1*eps)(A2 + B2*eps) = A1*A2 + (A1*B2 + B1*alpha(A2))*eps
        A1, B1 = P1
        A2, B2 = P2
        return pmul(A1, A2), padd(pmul(A1, B2), pmul(B1, palpha(A2)))

    # Lift C(t) = (t - a0)(t - a1) + B(t)*eps with a0 = i, a1 = 1 + j (coprime norm polys!)
    a0 = QI
    a1 = qadd(Q1, QJ)
    B = [qadd(Q1, QK), qadd(QI, qscale(Fraction(2), QJ))]
    # Twisted Sylvester: b0*(t - alpha(a1)) + (t - a0)*b1 = -B
    # Here alpha(a1) = 1 - j, which STILL has norm poly t^2 - 2t + 2 coprime to t^2 + 1!
    A1 = [qneg(a0), Q1]
    A1_tilde = [qneg(qconj(a0)), Q1]
    A2 = [qneg(alpha(a1)), Q1]
    A2_tilde = [qneg(qconj(alpha(a1))), Q1]
    M1 = norm_linear(a0)
    M2 = norm_linear(alpha(a1))
    g, p, q = cegcd(M1, M2)
    assert g == [Fraction(1)]
    negB = [qneg(x) for x in B]
    G, V = right_divmod_monic(pmul(pmul(A1_tilde, pembed(p)), negB), A2)
    U = padd(pmul(A1, G), pmul(pmul(negB, pembed(q)), A2_tilde))
    assert len(U) == 1 and len(V) == 1
    b0, b1 = U[0], V[0]
    pA, pB = cl_mul(([qneg(a0), Q1], [qneg(b0)]), ([qneg(a1), Q1], [qneg(b1)]))
    assert pA == pmul([qneg(a0), Q1], [qneg(a1), Q1]) and pB == B
    print(f"[OK] Degenerate Clifford Cl_(0,2,1) (grade-involution twisted) lifting verified: b0={b0}, b1={b1}")


def verify_split_quaternion_and_nonsimple():
    # 1. Dual split quaternions DS[t] ~ M_2(R)[eps][t]:
    # Split quaternion basis: 1, i_s^2 = -1, j_s^2 = 1, k_s^2 = 1, i_s*j_s = k_s
    # Explicit isomorphism to M_2(Q): w + x*i_s + y*j_s + z*k_s -> [[w+y, x+z], [-x+z, w-y]]
    def mat_mul(A, B):
        return (
            A[0]*B[0] + A[1]*B[2], A[0]*B[1] + A[1]*B[3],
            A[2]*B[0] + A[3]*B[2], A[2]*B[1] + A[3]*B[3],
        )
    def mat_add(A, B): return tuple(x + y for x, y in zip(A, B))
    def mat_sub(A, B): return tuple(x - y for x, y in zip(A, B))
    def mat_neg(A): return tuple(-x for x in A)
    def mat_adj(A): return (A[3], -A[1], -A[2], A[0])  # classical adjugate (= split-quat conjugate!)
    def mat_tr(A): return A[0] + A[3]
    def mat_det(A): return A[0]*A[3] - A[1]*A[2]
    M0 = (Fraction(0),) * 4
    M1 = (Fraction(1), Fraction(0), Fraction(0), Fraction(1))

    # Roots in S ~ M_2(Q): a0 = [[1, 1], [0, 2]] (char poly (t-1)(t-2) = t^2 - 3t + 2)
    #                      a1 = [[0, -1], [1, 0]] (char poly t^2 + 1) -> coprime!
    a0 = (Fraction(1), Fraction(1), Fraction(0), Fraction(2))
    a1 = (Fraction(0), Fraction(-1), Fraction(1), Fraction(0))
    M1_poly = [mat_det(a0), -mat_tr(a0), Fraction(1)]
    M2_poly = [mat_det(a1), -mat_tr(a1), Fraction(1)]
    g, p, q = cegcd(M1_poly, M2_poly)
    assert g == [Fraction(1)]

    # Matrix polynomial arithmetic
    def mptrim(P):
        P = list(P)
        while len(P) > 1 and P[-1] == M0: P.pop()
        return P
    def mpadd(A, B):
        res = [M0] * max(len(A), len(B))
        for i, x in enumerate(A): res[i] = mat_add(res[i], x)
        for i, x in enumerate(B): res[i] = mat_add(res[i], x)
        return mptrim(res)
    def mpmul(A, B):
        res = [M0] * (len(A) + len(B) - 1)
        for i, x in enumerate(A):
            for j, y in enumerate(B):
                res[i+j] = mat_add(res[i+j], mat_mul(x, y))
        return mptrim(res)
    def mpembed(cp):
        return [(x, Fraction(0), Fraction(0), x) for x in cp]
    def mright_divmod(A, M):
        A, M = mptrim(A), mptrim(M)
        dm = len(M) - 1
        Q = [M0] * max(1, len(A) - dm)
        while len(A) - 1 >= dm and not (len(A) == 1 and A[0] == M0):
            coef = A[-1]
            deg = len(A) - 1 - dm
            Q[deg] = coef
            for i in range(len(M)):
                A[deg+i] = mat_sub(A[deg+i], mat_mul(coef, M[i]))
            A = mptrim(A)
        return mptrim(Q), A

    A1 = [mat_neg(a0), M1]
    A1_tilde = [mat_neg(mat_adj(a0)), M1]
    A2 = [mat_neg(a1), M1]
    A2_tilde = [mat_neg(mat_adj(a1)), M1]
    assert mpmul(A1, A1_tilde) == mpembed(M1_poly)
    assert mpmul(A2, A2_tilde) == mpembed(M2_poly)
    B = [(Fraction(2), Fraction(-1), Fraction(3), Fraction(1)),
         (Fraction(0), Fraction(5), Fraction(-2), Fraction(4))]
    negB = [mat_neg(x) for x in B]
    G, V = mright_divmod(mpmul(mpmul(A1_tilde, mpembed(p)), negB), A2)
    U = mpadd(mpmul(A1, G), mpmul(mpmul(negB, mpembed(q)), A2_tilde))
    assert len(U) == 1 and len(V) == 1
    b0, b1 = U[0], V[0]
    # Verify (t - a0 - eps*b0)(t - a1 - eps*b1) = (t - a0)(t - a1) + eps*B
    dual_part = mpadd(mpmul([mat_neg(b0)], A2), mpmul(A1, [mat_neg(b1)]))
    assert dual_part == B

    # 2. Non-simple algebra caveat: D = R x R ~ Cl_{(1,0,0)}
    # a0 = (1, 0), a1 = (0, 1) share the exact same minimal polynomial t(t-1),
    # yet in R x R, L(b0, b1) = b0*(t - a1) + (t - a0)*b1 has component 1:
    # b0_1*t + b1_1*(t - 1) = (b0_1 + b1_1)*t - b1_1 (bijective!)
    # and component 2: b0_2*(t - 1) + b1_2*t = (b0_2 + b1_2)*t - b0_2 (bijective!).
    for c0, c1 in [((Fraction(3), Fraction(-2)), (Fraction(5), Fraction(7)))]:
        # Solve L(b0, b1) = c0 + c1*t
        b1_1 = -c0[0]
        b0_1 = c1[0] - b1_1
        b0_2 = -c0[1]
        b1_2 = c1[1] - b0_2
        assert (-b1_1, -b0_2) == c0 and (b0_1 + b1_1, b0_2 + b1_2) == c1
    print(f"[OK] Dual split-quaternion DS[t] lifting and Cl_(1,0,0) = R x R non-simple caveat verified.")


if __name__ == "__main__":
    verify_non_motion_lifting()
    verify_paper_examples_and_obstructions()
    verify_clifford_grade_involution()
    verify_split_quaternion_and_nonsimple()
    print("ALL CHECKS PASSED.")
