"""Small fixed-sector determinant checks, using signed fermion insertions and deletions."""
from fractions import Fraction
from itertools import combinations


def determinants(m, n):
    return [sum(1 << i for i in subset) for subset in combinations(range(m), n)]


def monomial(source, create, remove):
    state = source
    sign = 1
    for inserting, indices in ((False, remove), (True, reversed(create))):
        for index in indices:
            bit = 1 << index
            if bool(state & bit) == inserting:
                return None, 0
            if (state & (bit - 1)).bit_count() % 2:
                sign = -sign
            state ^= bit
    return state, sign


def hop(source, p, q):
    a, left = monomial(source, (p,), (q,))
    b, right = monomial(source, (q,), (p,))
    return (a, left) if left else (b, right)


def compose(first, second, source):
    mid, sign = second(source)
    if not sign:
        return None, 0
    target, sign2 = first(mid)
    return target, sign * sign2


def sector(m, n, k):
    P, Q = tuple(range(k)), tuple(range(k, 2*k))
    p, q = 2*k, 2*k+1
    pmask, qmask = (1 << k)-1, ((1 << k)-1) << k
    basis = determinants(m,n)
    sources = [s for s in basis if s & (pmask | qmask) == qmask]
    finals = {s ^ pmask ^ qmask for s in sources}
    def observable(s):
        forward = monomial(s, P, Q)
        return forward if forward[1] else monomial(s, Q, P)
    def hamiltonian(s):
        return hop(s,p,q) if s & 1 else (None,0)
    far = 0
    for s in basis:
        a, ha = compose(hamiltonian, observable, s)
        b, hb = compose(observable, hamiltonian, s)
        for t in {a,b} - {None}:
            coefficient = (ha if t == a else 0) - (hb if t == b else 0)
            if coefficient:
                assert (s ^ t).bit_count() == 2*(k+1)
                assert abs(coefficient) == 1
                far += 1
    assert far >= 2
    projections = 0
    for j in range(k+1):
        for creators in combinations(range(m), j):
            for removers in combinations(range(m), j):
                if not set(Q).issubset(removers) or not set(P).issubset(creators):
                    # Check the implied zero on actual source determinants.
                    assert all(monomial(s,creators,removers)[0] not in finals for s in sources)
                else:
                    entries = [monomial(s,creators,removers) for s in sources]
                    assert [t for t, _ in entries] == [s ^ pmask ^ qmask for s in sources]
                    assert {sign for _, sign in entries} == {1}
                projections += 1
    w, r = m-2*k, n-k
    energies = {int(0 in c)-int(1 in c) for c in combinations(range(w),r)}
    assert energies == ({-1,1} if w==2 else {-1,0,1})
    return far, projections


if __name__ == '__main__':
    far = visible = sectors = disks = 0
    for k in (1,2,3):
        for w in (2,3,4):
            for r in range(1,w):
                count, restrictions = sector(2*k+w,k+r,k)
                far += count
                visible += restrictions
                sectors += 1
    for a in range(-9,10):
        t = Fraction(a,4)
        c,s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        for three in (False,True):
            x = c if not three or c >= 0 else 0
            def radius(u,v):
                values = [(c-u)**2+(s-v)**2, (c-u)**2+(-s-v)**2]
                if three:
                    values.append((1-u)**2+v*v)
                return max(values)
            expected = s*s if not three or c>=0 else 1
            assert radius(x,0) == expected
            for i,j in ((-1,0),(0,0),(1,0),(-1,1),(3,-2),(a,1)):
                assert radius(Fraction(i,4),Fraction(j,4)) >= expected
                disks += 1
    print(f'{sectors} sectors, {far} invisible commutator entries, {visible} visible compressions, {disks} disk comparisons passed')
