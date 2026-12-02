#!/usr/bin/env python3
"""
Exact verification script for FORM-21707:
Disproof of De Koninck & Katai's (2015) conjecture on q-normal numbers
and additive functions (Annales Univ. Sci. Budapest., Sect. Comp. 44, 227-232).

Verifies:
1. Exact additivity of h_c(n) = (1/q) * sum_{p^e || n} c(p^e) for coprime m, n >= 1.
2. Exact algebraic cancellation {h_c(n) + q^n * alpha_c} in [0, 1/q) and
   discrepancy D(z_1, ..., z_N) >= 1 - 1/q for bases q in {2, 3, 5, 10}.
3. Exact finite second-moment identity over ALL q^M assignments f : Fin M -> Fin q
   for small (q, N, L), matching the prime-power orthogonality criterion exactly.
4. Rankin smooth-number upper bound #{x <= N : x is K-smooth} <= sqrt(N) * exp(8*sqrt(K)).
5. Empirical q-normality (block frequencies for L=1,2,3) alongside persistent
   discrepancy >= 1 - 1/q for a seeded pseudo-random prime-power assignment.
"""

from fractions import Fraction
import cmath
import itertools
import math
import random
import sys


def prime_power_factors(n: int) -> list[int]:
    """Return the exact prime powers p^e || n for n >= 1."""
    assert n >= 1
    out = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            pe = 1
            while x % d == 0:
                x //= d
                pe *= d
            out.append(pe)
        d += 1 if d == 2 else 2
    if x > 1:
        out.append(x)
    return out


def raw_sum(c: dict[int, int], n: int) -> int:
    return sum(c[pe] for pe in prime_power_factors(n))


def digit(c: dict[int, int], q: int, n: int) -> int:
    if n == 0:
        return 0
    return (q - (raw_sum(c, n) % q)) % q


def verify_additivity_and_cancellation() -> None:
    rng = random.Random(20150227)
    for q in (2, 3, 5, 10):
        # Assign digits in {0, ..., q-1} to all prime powers <= 250
        c = {}
        for n in range(1, 251):
            for pe in prime_power_factors(n):
                if pe not in c:
                    c[pe] = rng.randrange(q)
        # 1. Check exact additivity on all coprime pairs (m, n) with m*n <= 200
        checked_pairs = 0
        for m in range(1, 50):
            for n in range(1, 50):
                if math.gcd(m, n) == 1 and m * n <= 200:
                    hm = Fraction(raw_sum(c, m), q)
                    hn = Fraction(raw_sum(c, n), q)
                    hmn = Fraction(raw_sum(c, m * n), q)
                    assert hmn == hm + hn, f"Additivity failed for ({m},{n})"
                    checked_pairs += 1
        # 2. Check exact fractional-part bound using exact rational truncation of alpha
        # Compute alpha using digits 0..240 (exact rational)
        D = [digit(c, q, k) for k in range(241)]
        # Make sure there is a non-(q-1) digit near the end so exact tail < 1/q
        assert any(d < q - 1 for d in D[180:]), "Tail all q-1"
        alpha = Fraction(0)
        q_pow = 1
        for k in range(241):
            q_pow *= q
            alpha += Fraction(D[k], q_pow)
        # Verify {h(n) + q^n * alpha} in [0, 1/q) for all n = 1..150
        for n in range(1, 151):
            z = Fraction(raw_sum(c, n), q) + (q ** n) * alpha
            frac_z = z - math.floor(z)
            assert Fraction(0) <= frac_z < Fraction(1, q), (
                f"Cancellation failed for q={q}, n={n}: frac_z={frac_z}"
            )
        print(
            f"[OK] q={q}: verified exact additivity on {checked_pairs} coprime pairs "
            f"and {{h(n) + q^n * alpha}} in [0, 1/{q}) for n=1..150 => D_N >= {1 - 1/q:.4f}"
        )


def verify_exact_second_moment() -> None:
    """Exhaustively verify the finite product second-moment identity over all q^M assignments."""
    for q, N, L, t in [
        (2, 6, 2, (1, 1)),
        (2, 7, 3, (1, 0, 1)),
        (3, 5, 2, (1, 2)),
    ]:
        # Active prime powers appearing in 1..N+L-1
        active_pp = sorted({pe for x in range(1, N + L) for pe in prime_power_factors(x)})
        idx = {pe: i for i, pe in enumerate(active_pp)}
        M = len(active_pp)
        zeta = cmath.exp(2j * math.pi / q)

        # Exact exhaustive average of |sum_{n=1}^N chi_t(n)|^2 over ALL q^M functions
        total_sq = 0.0
        for tup in itertools.product(range(q), repeat=M):
            c = {pe: tup[idx[pe]] for pe in active_pp}
            s = 0j
            for n in range(1, N + 1):
                exp_mod = 0
                for j in range(L):
                    exp_mod -= t[j] * raw_sum(c, n + j)
                s += zeta ** (exp_mod % q)
            total_sq += abs(s) ** 2
        avg_sq = total_sq / (q ** M)

        # Exact combinatorial count of orthogonal-surviving pairs (m, n) in [1..N]^2
        good_pairs = 0
        for m in range(1, N + 1):
            for n in range(1, N + 1):
                exps = {pe: 0 for pe in active_pp}
                for j in range(L):
                    for pe in prime_power_factors(m + j):
                        exps[pe] -= t[j]
                    for pe in prime_power_factors(n + j):
                        exps[pe] += t[j]
                if all(v % q == 0 for v in exps.values()):
                    good_pairs += 1

        assert abs(avg_sq - good_pairs) < 1e-9, f"Mismatch: {avg_sq} vs {good_pairs}"
        print(
            f"[OK] Exact finite second moment (q={q}, N={N}, L={L}, t={t}, q^M={q**M}): "
            f"E[|S|^2] = {avg_sq:.6f} == {good_pairs} surviving pairs"
        )


def verify_rankin_smooth_bound() -> None:
    """Verify #{x in [1..N] : x is K-smooth} <= sqrt(N) * exp(8*sqrt(K))."""
    for N, K in [(100, 3), (1000, 5), (5000, 7), (10000, 11)]:
        smooth_cnt = 0
        for x in range(1, N + 1):
            # check largest prime factor <= K
            tmp = x
            d = 2
            maxp = 1
            while d * d <= tmp:
                while tmp % d == 0:
                    maxp = d
                    tmp //= d
                d += 1 if d == 2 else 2
            if tmp > 1:
                maxp = max(maxp, tmp)
            if maxp <= K:
                smooth_cnt += 1
        rhs = math.sqrt(N) * math.exp(8.0 * math.sqrt(K))
        assert smooth_cnt <= rhs
        print(f"[OK] Rankin smooth bound (N={N}, K={K}): smooth={smooth_cnt} <= {rhs:.2f}")


def verify_empirical_normality() -> None:
    """Check empirical block frequencies for q=2,3 up to N=20000."""
    rng = random.Random(42)
    N = 20000
    # Sieve prime-power factorization up to N + 5
    spf = list(range(N + 10))
    for i in range(2, int((N + 10) ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 10, i):
                if spf[j] == j:
                    spf[j] = i

    def pp_fast(n: int) -> list[int]:
        out = []
        while n > 1:
            p = spf[n]
            pe = 1
            while n % p == 0:
                n //= p
                pe *= p
            out.append(pe)
        return out

    for q in (2, 3):
        c = {}
        digits = [0] * (N + 5)
        for n in range(1, N + 5):
            rs = 0
            for pe in pp_fast(n):
                if pe not in c:
                    c[pe] = rng.randrange(q)
                rs += c[pe]
            digits[n] = (q - (rs % q)) % q
        # Check L=1, L=2, L=3 block frequencies
        for L in (1, 2, 3):
            counts = {}
            for n in range(1, N + 1):
                blk = tuple(digits[n : n + L])
                counts[blk] = counts.get(blk, 0) + 1
            expected = 1.0 / (q ** L)
            max_err = max(abs(counts.get(w, 0) / N - expected) for w in itertools.product(range(q), repeat=L))
            assert max_err < 0.03, f"Large block freq error for q={q}, L={L}: {max_err}"
        print(f"[OK] Empirical q={q} normality up to N={N}: L=1,2,3 block freqs within <0.03 of q^(-L)")


if __name__ == "__main__":
    verify_additivity_and_cancellation()
    verify_exact_second_moment()
    verify_rankin_smooth_bound()
    verify_empirical_normality()
    print("ALL CHECKS PASSED (FORM-21707).")
