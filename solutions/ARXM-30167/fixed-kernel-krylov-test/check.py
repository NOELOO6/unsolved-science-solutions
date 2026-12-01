"""Small rational cross-checks for the finite minimum-residual identity."""
from fractions import Fraction as F
from math import comb


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def apply(matrix, x):
    return [dot(row, x) for row in matrix]


def solve(matrix, rhs):
    a = [[F(v) for v in row] + [F(y)] for row, y in zip(matrix, rhs)]
    for k in range(len(a)):
        pivots = [i for i in range(k, len(a)) if a[i][k]]
        if not pivots:
            return None
        i = pivots[0]
        a[k], a[i] = a[i], a[k]
        a[k] = [v / a[k][k] for v in a[k]]
        for j in range(len(a)):
            if j != k:
                a[j] = [v - a[j][k]*w for v, w in zip(a[j], a[k])]
    return [row[-1] for row in a]


def arcsine_check():
    count = 0
    for rho in [F(4, 3), F(3, 2), F(2), F(3)]:
        s = (rho-1/rho)/2
        def entry(j, k):
            total = F(0)
            for a in range(j+1):
                for b in range(k+1):
                    degree = a+b
                    if degree % 2:
                        continue
                    moment = F(comb(degree, degree//2), 2**degree)
                    sign = 1 if (a-b) % 4 == 0 else -1
                    total += sign*comb(j, a)*comb(k, b)*s**(j+k-degree)*moment
            return total
        H = [[entry(j,k) for k in range(10)] for j in range(10)]
        for N in range(1, 10):
            b = [row[0] for row in H[1:N+1]]
            G = [row[1:N+1] for row in H[1:N+1]]
            coeff = solve(G,b)
            lam = H[0][0]-dot(b,coeff)
            K = 1 + sum((rho**(2*k)+rho**(-2*k)+2*(-1)**k)/2 for k in range(1,N+1))
            assert lam*K == 1
            count += 1
    return count


def finite_checks():
    count = 0
    for s in [F(1), F(2), F(3)]:
        for absorption in [(1,1,1), (2,1,4), (1,3,2), (4,1,1)]:
            for t in (1, 2):
                skew = [[0,t,0],[-t,0,1],[0,-1,0]]
                A = [[F(skew[i][j] + (absorption[i] if i == j else 0)) for j in range(3)] for i in range(3)]
                B = [[F(skew[i][j] + (s if i == j else 0)) for j in range(3)] for i in range(3)]
                d = max(abs(a-s) for a in absorption)
                L, D = 1+d/s, 1+d/min(absorption)
                for g in ([1,0,0],[1,1,0],[1,-1,2]):
                    exact = solve(A,g)
                    cols = [list(g)]
                    for _ in range(3):
                        cols.append(apply(A, cols[-1]))
                    normal = [solve(B,h) for h in cols]
                    for N in range(1, 4):
                        fit = normal[1:N+1]
                        G = [[dot(x,y) for y in fit] for x in fit]
                        b = [dot(x,normal[0]) for x in fit]
                        p = solve(G,b)
                        if p is None:
                            continue
                        err = [exact[j]-sum(p[i]*cols[i][j] for i in range(N)) for j in range(3)]
                        residual = [normal[0][j]-sum(p[i]*fit[i][j] for i in range(N)) for j in range(3)]
                        lam = dot(normal[0],normal[0])-dot(b,p)
                        assert dot(residual,residual) == lam
                        assert lam/L**2 <= dot(err,err) <= D**2*lam
                        count += 1
    return count


if __name__ == '__main__':
    print(arcsine_check(), 'exact arcsine minima;', finite_checks(), 'variable-absorption residual comparisons passed')
