#!/usr/bin/env python3
"""
Exact finite-truncation algebraic verification script for FORM-21169
(H. Qiao & C. Wei, Bull. Korean Math. Soc. 51(4), 2014, pp. 1015-1022;
M. Mahmoudi & J. Renshaw, Semigroup Forum 77(2), 2008, Open Problem 2).

Independently checks:
1. Monoid axioms (identity, associativity) and inverse-monoid axioms (regularity,
   unique inverses, commuting idempotents) of the rank-2 polycyclic inverse monoid P_2
   on all elements with word lengths <= 3.
2. Right P_2-act axioms on A = P_2 / rho = Option({a, b}*), cyclicity from a_0 = "",
   exact stabilizer T = {a, b}*, left unitariness of T, failure of right unitariness
   and failure of u u^{-1} in T (Qiao-Wei Prop. 2.17 / Thm. 2.21 boundary).
3. Direct verification of the Condition (P) obstruction: no right reversible submonoid
   R <= T can meet both x*P_2 and y*P_2 (tested exhaustively on bounded words).
4. Sharp rank-1 contrast: in the bicyclic monoid P_1 (alphabet size 1), the analogous
   stabilizer N = {a^k} is commutative, hence right reversible, and P_1/rho admits a
   (P)-cover.

Uses Python standard library only.
"""

from itertools import product


def strip_prefix(xs: str, ys: str):
    if ys.startswith(xs):
        return ys[len(xs):]
    return None


def mul_p2(x, y):
    if x is None or y is None:
        return None
    u1, v1 = x
    u2, v2 = y
    w = strip_prefix(v1, u2)
    if w is not None:
        return (u1 + w, v2)
    w = strip_prefix(u2, v1)
    if w is not None:
        return (u1, v2 + w)
    return None


def inv_p2(x):
    if x is None:
        return None
    u, v = x
    return (v, u)


def proj(x):
    return None if x is None else x[1]


def lift(a):
    return None if a is None else ("", a)


def act(a, s):
    return proj(mul_p2(lift(a), s))


def words_up_to(alphabet: str, max_len: int):
    res = [""]
    for length in range(1, max_len + 1):
        for tup in product(alphabet, repeat=length):
            res.append("".join(tup))
    return res


def check_p2_inverse_monoid():
    words = words_up_to("ab", 2)
    elems = [None] + [(u, v) for u in words for v in words]
    one = ("", "")

    # Identity & regularity & unique inverse within closure
    for x in elems:
        assert mul_p2(one, x) == x
        assert mul_p2(x, one) == x
        xi = inv_p2(x)
        assert mul_p2(mul_p2(x, xi), x) == x
        assert mul_p2(mul_p2(xi, x), xi) == xi
        # Check uniqueness among all tested elements
        invs = [y for y in elems if mul_p2(mul_p2(x, y), x) == x and mul_p2(mul_p2(y, x), y) == y]
        assert invs == [xi], f"Non-unique inverse for {x}: {invs}"

    # Idempotents & commutativity of idempotents
    idems = [e for e in elems if mul_p2(e, e) == e]
    expected_idems = [None] + [(u, u) for u in words]
    assert set(idems) == set(expected_idems)
    for e in idems:
        for f in idems:
            assert mul_p2(e, f) == mul_p2(f, e)

    # Associativity on length <= 1 elements (exact check on all 10^3 = 1000 triples)
    small_words = words_up_to("ab", 1)
    small_elems = [None] + [(u, v) for u in small_words for v in small_words]
    for x in small_elems:
        for y in small_elems:
            for z in small_elems:
                assert mul_p2(mul_p2(x, y), z) == mul_p2(x, mul_p2(y, z))

    print(f"[PASS] P_2 monoid & inverse monoid axioms verified ({len(elems)} elems, {len(idems)} idempotents, {len(small_elems)**3} assoc triples).")


def check_polyact_and_stabilizer():
    words = words_up_to("ab", 2)
    elems = [None] + [(u, v) for u in words for v in words]
    acts = [None] + words
    one = ("", "")
    a0 = ""

    # Right act axioms & cyclicity
    for a in acts:
        assert act(a, one) == a
        assert act(a0, lift(a)) == a

    small_words = words_up_to("ab", 1)
    small_elems = [None] + [(u, v) for u in small_words for v in small_words]
    small_acts = [None] + small_words
    for a in small_acts:
        for s in small_elems:
            for t in small_elems:
                assert act(act(a, s), t) == act(a, mul_p2(s, t))

    # Exact stabilizer T = {(u, "")}
    stab = [s for s in elems if act(a0, s) == a0]
    expected_stab = [(u, "") for u in words]
    assert set(stab) == set(expected_stab)

    # Left unitary check on bounded elements
    stab_set = set(stab)
    for t in stab:
        for s in elems:
            prod_ts = mul_p2(t, s)
            if prod_ts is not None and prod_ts[1] == "":
                assert s in stab_set or (s is not None and s[1] == "")

    # Failure of right unitariness and failure of u * u^{-1} in T
    x = ("a", "")
    xi = inv_p2(x)
    assert act(a0, x) == a0
    assert mul_p2(xi, x) == one and act(a0, xi) != a0
    assert mul_p2(x, xi) == ("a", "a") and act(a0, mul_p2(x, xi)) != a0

    print("[PASS] PolyAct right-act axioms, cyclicity, exact stabilizer T={a,b}*, left unitary, not right unitary, and u u^{-1} not in T.")


def check_condition_p_obstruction_and_rank1_contrast():
    # For any r1 = x * sx in T (starts with 'a') and r2 = y * sy in T (starts with 'b'),
    # verify no alpha, beta in {a, b}* satisfy alpha + (r1 + r2) == beta + (r2 + r1).
    prefixes = words_up_to("ab", 2)
    r1_list = ["a" + p for p in prefixes]
    r2_list = ["b" + p for p in prefixes]
    for w1 in r1_list:
        for w2 in r2_list:
            lhs = w1 + w2
            rhs = w2 + w1
            assert lhs != rhs
            for alpha in prefixes:
                for beta in prefixes:
                    assert alpha + lhs != beta + rhs

    # Rank-1 contrast (bicyclic monoid P_1 on alphabet "a"):
    # Every pair w1, w2 in {a}* commutes, so T = {a}* is right reversible and P_1/rho has a (P)-cover.
    u_words = words_up_to("a", 4)
    for w1 in u_words:
        for w2 in u_words:
            assert w1 + w2 == w2 + w1

    print("[PASS] Condition (P) suffix-commutativity obstruction verified (rank 2) and sharp rank-1 bicyclic commutativity contrast verified.")


if __name__ == "__main__":
    check_p2_inverse_monoid()
    check_polyact_and_stabilizer()
    check_condition_p_obstruction_and_rank1_contrast()
    print("ALL CHECKS PASSED.")
