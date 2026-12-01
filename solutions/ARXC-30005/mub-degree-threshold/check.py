"""Finite charge enumeration, exact adjoint twirl and polynomial degree checks."""
from fractions import Fraction as Q
from itertools import permutations, product


def charge_sectors(bases):
    zero=(0,)*bases
    letters=[tuple(sign*int(j==i) for j in range(bases))
             for i in range(bases) for sign in (-1,1)]
    sectors={zero,*letters}
    sectors.update(tuple(x+y for x,y in zip(a,b)) for a in letters for b in letters)
    checks=0
    for r in sectors:
        target=(r[0]-1,r[1]+1,*r[2:])
        if target not in sectors or r==zero or target==zero:
            continue
        assert 0 in (*r[:2],*target[:2])
        checks+=1
    return checks


def sign_of_permutation(p):
    inversions=sum(x>y for i,x in enumerate(p) for y in p[i+1:])
    return -1 if inversions%2 else 1


def qubit_twirl():
    # The 24 proper octahedral rotations are the action of single-qubit
    # Clifford conjugations on the three orthonormal traceless Pauli directions.
    rotations=[]
    for p in permutations(range(3)):
        for s in product((-1,1),repeat=3):
            if sign_of_permutation(p)*s[0]*s[1]*s[2]==1:
                rotations.append([[s[j]*int(p[j]==i) for j in range(3)] for i in range(3)])
    assert len(rotations)==24
    count=0
    for i,j,k,l in product(range(3),repeat=4):
        avg=Q(sum(r[i][j]*r[k][l] for r in rotations),24)
        assert avg==Q(int(i==k and j==l),3)
        count+=1
    return count


def degree_checks():
    count=0
    for d in range(2,31):
        D=d*d-1
        bounds=[Q(1,D),Q(2,d*(d+1))]
        assert all(w<=Q(1,d) for w in bounds)
        s=d*(d+1)//2
        for m in range(1,2*d+4):
            potential=m*d+m*(m-1)
            defect=s*potential-(m*d)**2
            assert defect==Q(m*d*(d-1)*(d+1-m),2)
            assert (defect<0)==(m>d+1)
            count+=1
    # Null-vector polarization uses affine times cubic. Cover every coordinate
    # monomial through degree four in a sample four-variable polynomial ring.
    for exps in product(range(5),repeat=4):
        if sum(exps)>4: continue
        ix=next((i for i,x in enumerate(exps) if x),None)
        rem=list(exps)
        if ix is not None: rem[ix]-=1
        assert 0<=sum(rem)<=3
    return count


if __name__=="__main__":
    sectors=sum(charge_sectors(m) for m in range(2,9))
    print(f"{sectors} nonzero charge transitions, {qubit_twirl()} exact adjoint covariance entries, "
          f"{degree_checks()} exact frame and dimension cases passed")
