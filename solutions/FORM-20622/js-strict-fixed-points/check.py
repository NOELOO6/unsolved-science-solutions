#!/usr/bin/env python3
"""Exact rational verification script complementing JSStrictFixedPoint.lean (FORM-20622).

Uses only Python stdlib (`fractions.Fraction`) to verify:
1. Counterexample without `(a4u)`: on N with
   Theta(n, n) = 0, Theta(n, n+1) = 2^{-(n+1)}, Theta(n, m) = 3^{|n-m|-2} (|n-m| >= 2),
   and T(n) = {n + 1}:
   - Symmetry, nonnegativity, separation (a1);
   - Exact quasi-contraction H_Theta(T n, T m) <= (1/2) * N_Theta(n, m) on all pairs in {0..24}^2;
   - Approximate strict fixed point property: strictDisp(n) = 2^{-(n+1)} -> 0;
   - No fixed point at all (n + 1 != n);
   - Direct violation of `(a4u)` on x_n = n, y_n = n + 1, z_n = n + 2:
     Theta(x_n, y_n) = 2^{-(n+1)} -> 0 while |Theta(x_n, z_n) - Theta(y_n, z_n)| = |1 - 2^{-(n+2)}| -> 1.
2. Non-metric complete JS-metric space ([0, inf), u + v):
   - Fails metric reflexivity: Theta(1, 1) = 2 != 0;
   - Satisfies exact shift bound |(x + z) - (y + z)| <= x + y = Theta(x, y) for all x, y, z >= 0.
"""
from __future__ import annotations

from fractions import Fraction


def counter_theta(n: int, m: int) -> Fraction:
    if n == m:
        return Fraction(0)
    d = abs(n - m)
    if d == 1:
        return Fraction(1, 2) ** (min(n, m) + 1)
    return Fraction(3) ** (d - 2)


def main() -> None:
    N = 25
    for n in range(N):
        assert counter_theta(n, n) == 0
        assert n + 1 != n
        for m in range(N):
            t_nm = counter_theta(n, m)
            assert t_nm >= 0
            assert t_nm == counter_theta(m, n)
            assert (t_nm == 0) == (n == m)
            h_val = counter_theta(n + 1, m + 1)
            n_val = max(
                counter_theta(n, m),
                counter_theta(n, n + 1),
                counter_theta(m, m + 1),
                counter_theta(n, m + 1),
                counter_theta(m, n + 1),
            )
            assert h_val <= Fraction(1, 2) * n_val, (n, m, h_val, n_val)

    # Verify ASFPP decay and direct failure of (a4u)
    assert counter_theta(20, 21) == Fraction(1, 2) ** 21
    for n in range(1, 20):
        gap = abs(counter_theta(n, n + 2) - counter_theta(n + 1, n + 2))
        assert gap == Fraction(1) - Fraction(1, 2) ** (n + 2)
        assert gap >= Fraction(3, 4)

    # Verify non-metric dislocated JS-metric space ([0, inf), u + v)
    pts = [Fraction(i, 4) for i in range(12)]
    assert Fraction(1) + Fraction(1) == Fraction(2) != 0
    for x in pts:
        for y in pts:
            for z in pts:
                assert abs((x + z) - (y + z)) <= x + y

    print("FORM-20622 check.py PASSED")
    print(f"  counterJSSpace verified exact (1/2)-quasi-contraction on {N}^2 = {N*N} pairs with ASFPP and no fixed point")
    print(f"  (a4u) failure witness at n=19: Theta(x_n,y_n)=2^-20, |Theta(x_n,z_n)-Theta(y_n,z_n)|={1 - Fraction(1,2)**21}")
    print(f"  dislocatedJS ([0,inf), u+v) non-metric shift bound verified on {len(pts)}^3 = {len(pts)**3} triples")


if __name__ == "__main__":
    main()
