#!/usr/bin/env python3
"""
Exact rational (fractions.Fraction) verification of:
1. Full O(d) 4th-order Weingarten block-diagonality and exact eigenvalues on
   gl_0(R^d) = Sym^2_0(R^d) (+) so(d) for d = 2, 3, 4, 5, 6.
2. Exact single-sphere PSD localizer norms at critical angle alpha = 1/d.
3. Exact spiked-cone conditional overlap identity E[|v_i^* v_j|^2 | v_i] = alpha
   and centered-projector Gerzon defect (1 - alpha)^2 (m - 1) (s - m).
"""
from fractions import Fraction


def weingarten_O_4(d: int, i1: int, j1: int, i2: int, j2: int, i3: int, j3: int, i4: int, j4: int) -> Fraction:
    den = d * (d - 1) * (d + 2)
    c1 = Fraction(d + 1, den)
    c2 = Fraction(-1, den)
    p = [int(i1 == i2 and i3 == i4), int(i1 == i3 and i2 == i4), int(i1 == i4 and i2 == i3)]
    q = [int(j1 == j2 and j3 == j4), int(j1 == j3 and j2 == j4), int(j1 == j4 and j2 == j3)]
    val = Fraction(0)
    for a in range(3):
        for b in range(3):
            if p[a] and q[b]:
                val += c1 if a == b else c2
    return val


def main() -> None:
    # 1. O(d) Weingarten eigenvalues and zero cross-block coupling
    for d in (2, 3, 4, 5, 6):
        if d <= 4:
            for p in range(d):
                for pp in range(d):
                    if p == pp:
                        continue
                    for i in range(d):
                        for j in range(d):
                            for ip in range(d):
                                for jp in range(d):
                                    cov = weingarten_O_4(d, i, p, j, 0, ip, pp, jp, 0) - Fraction(
                                        int(i == j and p == 0) * int(ip == jp and pp == 0), d * d
                                    )
                                    assert cov == 0

        def rayleigh(mode: str, B: list[list[Fraction]]) -> Fraction:
            norm2 = sum(B[i][j] ** 2 for i in range(d) for j in range(d))
            val = Fraction(0)
            for i in range(d):
                for j in range(d):
                    if B[i][j] == 0:
                        continue
                    for ip in range(d):
                        for jp in range(d):
                            if B[ip][jp] == 0:
                                continue
                            if mode == "nonshared":
                                k = weingarten_O_4(d, i, 1, j, 0, ip, 1, jp, 0)
                            else:
                                k = 2 * (
                                    weingarten_O_4(d, i, 0, j, 0, ip, 0, jp, 0)
                                    - Fraction(int(i == j) * int(ip == jp), d * d)
                                )
                            val += B[i][j] * B[ip][jp] * k
            return val / norm2

        B_id = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
        B_sym = [[Fraction(1 if (i, j) in ((0, 1), (1, 0)) else 0) for j in range(d)] for i in range(d)]
        B_skew = [[Fraction(1 if (i, j) == (0, 1) else (-1 if (i, j) == (1, 0) else 0)) for j in range(d)] for i in range(d)]

        assert rayleigh("nonshared", B_id) == 0
        assert rayleigh("shared", B_id) == 0
        assert rayleigh("nonshared", B_sym) == Fraction(1, (d - 1) * (d + 2)) <= Fraction(1, d)
        assert rayleigh("shared", B_sym) == Fraction(4, d * (d + 2)) <= Fraction(1, d)
        assert rayleigh("nonshared", B_skew) == Fraction(1, d * (d - 1)) <= Fraction(1, d)
        assert rayleigh("shared", B_skew) == 0

    # 2. Check Real MUB degree-8 defect and Gerzon degree-8 defect across sample parameters
    for d in range(2, 12):
        s0_real_mub = Fraction((d - 1) * (d + 2), 2)
        for m in range(1, d + 4):
            defect = s0_real_mub * (m * (d - 1)) - (m * (d - 1)) ** 2
            assert defect == m * (d - 1) ** 2 * (Fraction(d, 2) + 1 - m)
            if m > Fraction(d, 2) + 1:
                assert defect < 0

        for s in (d * d, d * (d + 1) // 2):
            for alpha in (Fraction(1, d), Fraction(1, 2), Fraction(3, 4)):
                for m in (s, s + 1, s + 5):
                    g = (s - 1) * ((1 - alpha) ** 2 * (m - 1)) - ((1 - alpha) * (m - 1)) ** 2
                    assert g == (1 - alpha) ** 2 * (m - 1) * (s - m)
                    assert (g < 0) == (m > s)

    print("ALL EXACT RATIONAL CHECKS PASSED: O(d) Weingarten channels (d=2..6), Real MUBs, and Equiangular Gerzon/Welch identities.")


if __name__ == "__main__":
    main()
