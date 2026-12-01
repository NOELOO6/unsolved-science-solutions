"""Finite exact arrow checks and numerical evaluation of the explicit determinant."""
from cmath import exp, pi
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def law(probs):
    return [(word,prod(p if bit else 1-p for p,bit in zip(probs,word)))
            for word in product((0,1),repeat=len(probs))]


def pgf_terms(words,j):
    terms={}
    for word,prob in words:
        y=f=0
        for bit in word:
            if f==j: break
            if bit: y+=1
            else: f+=1
        key=(y,j-f)
        terms[key]=terms.get(key,0)+prob
    return terms


def pgf(terms,z):
    return sum(c*z**y/(2-z)**f for (y,f),c in terms.items())


def independent_checks():
    checks=duals=0
    for M in (2,3,4):
        words=law([F(i+2,i+3) for i in range(M)])
        for z in (F(0),F(1,5),F(2,3),F(9,10)):
            B=sum(p*z**sum(word)*(2-z)**(M-sum(word)) for word,p in words)
            for j in range(M,M+7):
                assert pgf(pgf_terms(words,j),z)==B/(2-z)**j
                checks+=1
    # Compare successes before jth failure with failures before (v+1)th success.
    # Both events are decided by the first j+v arrows.
    for j in range(1,6):
        for v in range(5):
            for word in product((0,1),repeat=j+v):
                stops_u=[i for i,b in enumerate(word) if not b]
                stops_v=[i for i,b in enumerate(word) if b]
                left=len(stops_u)>=j and sum(word[:stops_u[j-1]])<=v
                right=(len(stops_v)<=v or word[:stops_v[v]].count(0)>=j)
                assert left==right
                duals+=1
    return checks,duals


def solve(matrix,rhs):
    rows=[row[:]+[x] for row,x in zip(matrix,rhs)]
    for i in range(len(rows)):
        pivot=max(range(i,len(rows)),key=lambda j:abs(rows[j][i]))
        rows[i],rows[pivot]=rows[pivot],rows[i]
        a=rows[i][i]
        assert abs(a)>1e-8
        rows[i]=[x/a for x in rows[i]]
        for j in range(len(rows)):
            if j!=i:
                a=rows[j][i]
                rows[j]=[x-a*y for x,y in zip(rows[j],rows[i])]
    return [row[-1] for row in rows]


def evaluate(probs,terms=400):
    words=law(probs); M=len(probs)
    delta=2*sum(probs)-M
    jterms=[pgf_terms(words,j) for j in range(1,M)]
    # For independent cookie draws B(z) factors into M linear terms.
    num=16
    radius=.12
    quantities=[]
    for a in range(num):
        z=radius*exp(2j*pi*a/num)
        t=1/(1-z); w=1.
        acc=[0j]*(M+2)
        for k in range(terms):
            u=1-1/(t+k)
            acc[0]+=w
            for j,jrow in enumerate(jterms,1):
                acc[j]+=w*(u**j-pgf(jrow,u))
            acc[M]+=w*u
            if delta>2: acc[M+1]+=w*(t+k-1)
            w*=prod(p*u+(1-p)*(2-u) for p in probs)
        # Leading tail correction from w_K ~ C(z) K^(-delta).
        rem=w*terms/(delta-1)
        acc[0]+=rem
        acc[M]+=rem
        if delta>2: acc[M+1]+=w*terms**2/(delta-2)
        quantities.append(acc)
    coeff=[[sum(values[j]*exp(-2j*pi*a*r/num) for a,values in enumerate(quantities)).real/
            (num*radius**r) for r in range(M)] for j in range(M+2)]
    cs=solve(coeff[:M],[1.]+[0.]*(M-1))
    nonreturn=probs[0]*(1-sum(c*v for c,v in zip(cs,coeff[M])))
    speed=1/(1+2*sum(c*v for c,v in zip(cs,coeff[M+1]))) if delta>2 else 0
    return nonreturn,speed


def capped_backward(probs,cap):
    # Independent finite backward chain. Send every overshoot to the cap.
    words=law(probs)
    matrix=[]
    for v in range(cap+1):
        row=[0.]*(cap+1)
        for word,mass in words:
            a=b=0
            for bit in word:
                if a==v+1: break
                if bit: a+=1
                else: b+=1
            r=v+1-a
            if r==0:
                row[min(b,cap)]+=mass
            else:
                for f in range(max(0,cap-b)):
                    row[b+f]+=mass*comb(f+r-1,f)/2**(f+r)
        row[cap]+=1-sum(row)
        matrix.append(row)
    system=[[matrix[j][i]-(i==j) for j in range(cap+1)] for i in range(cap)]
    system.append([1.]*(cap+1))
    stationary=solve(system,[0.]*cap+[1.])
    return probs[0]*stationary[0],1/(1+2*sum(j*x for j,x in enumerate(stationary)))


if __name__=='__main__':
    finite,dual=independent_checks()
    print(f'{finite} exact PGF and {dual} exact dual-arrow checks passed')
    for probs in [[.9,.95],[.94,.97,.92],[.9,.8,.95,.85]]:
        u,v=evaluate(probs,300); U,V=evaluate(probs,600)
        assert abs(u-U)<5e-5 and abs(v-V)<5e-5
        if len(probs)==2:
            known=(2*sum(probs)-3)/(2*probs[1]-1)
            assert abs(U-known)<5e-5
        if len(probs)>2:
            small=capped_backward(probs,15); large=capped_backward(probs,30)
            for x,y,z in zip(small,large,(U,V)):
                assert x>=y-1e-10 and y>=z-2e-6 and abs(y-z)<.012, (x,y,z)
        print(probs, f'nonreturn ≈ {U:.6f}, speed ≈ {V:.6f}')
