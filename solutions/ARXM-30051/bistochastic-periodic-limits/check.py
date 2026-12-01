from fractions import Fraction as F
from itertools import permutations
from limits import limiting_phase, apply_tensor


def make_tensor(routes):
    # W(x) = sum_i x_i P_i x, then symmetrize the stochastic coefficients.
    m = len(routes)
    return [[[F(int(routes[i][j] == k)+int(routes[j][i] == k),2)
              for k in range(m)] for j in range(m)] for i in range(m)]


def main():
    linear_phases = 0
    for p in permutations(range(4)):
        P = make_tensor([p]*4)
        x = list(map(F,['1/10','2/10','3/10','4/10']))
        actual = x
        for n in range(12):
            assert limiting_phase(P,x,n) == actual
            actual = apply_tensor(P,actual)
            linear_phases += 1
    p = [(i+2)%6 for i in range(6)]
    r = [((i^1)+2)%6 for i in range(6)]
    P = make_tensor([p if i%2==0 else r for i in range(6)])
    examples = 0
    for entries in [[1,2,3,4,5,6],[9,0,2,0,4,0],[1,1,2,2,3,3],[0,2,0,3,0,7]]:
        x = [F(i,sum(entries)) for i in entries]
        v = x
        for n in range(5):
            target = limiting_phase(P,x,n)
            if all(x):
                for block in range(3):
                    z = ((block+n)%3)*2
                    assert target[z] == target[z+1] == (x[2*block]+x[2*block+1])/2
            else:
                # With a one-parity initial support every update is deterministic.
                assert target == v
            assert apply_tensor(P,target) == limiting_phase(P,x,n+1)
            err = sum((a-b)**2 for a,b in zip(v,target))
            v = apply_tensor(P,v)
            assert sum((a-b)**2 for a,b in zip(v,limiting_phase(P,x,n+1))) <= err
            examples += 1
    # Published three-type example has a vertex 3-cycle and primitive interior.
    P = [[[F(int(k == (2-i-j)%3)) for k in range(3)] for j in range(3)] for i in range(3)]
    for x in [[F(1),0,0],[F(1,2),F(1,3),F(1,6)]]:
        v = x
        for n in range(7):
            assert limiting_phase(P,x,n) == (v if max(x)==1 else [F(1,3)]*3)
            v = apply_tensor(P,v)
            examples += 1
    transient = [F(1,2),F(1,2),0]
    assert limiting_phase(P,transient,0) == transient
    for n in range(1,8):
        assert limiting_phase(P,transient,n) == [F(1,3)]*3
        examples += 1
    print(f'{linear_phases} permutation phases and {examples} nonlinear interior and boundary phases passed')


if __name__ == '__main__':
    main()
