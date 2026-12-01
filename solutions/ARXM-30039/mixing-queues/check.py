"""Exact queue identities for finite irrational and countable rational input."""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt


@dataclass(frozen=True)
class Scalar:
    a: int = 0
    b: int = 0
    c: int = 0

    def __add__(self, value):
        other = lift(value)
        return Scalar(self.a+other.a,self.b+other.b,self.c+other.c)

    __radd__ = __add__

    def __neg__(self):
        return Scalar(-self.a,-self.b,-self.c)

    def __sub__(self, value):
        return self + (-lift(value))

    def __rsub__(self, value):
        return lift(value) + (-self)

    def __mul__(self, value):
        assert isinstance(value,int)
        return Scalar(self.a*value,self.b*value,self.c*value)

    def bounds(self, scale):
        low = high = self.a*scale
        for rad,coeff in [(2,self.b),(3,self.c)]:
            approx = isqrt(rad*scale**2)
            low += min(coeff*approx,coeff*(approx+1))
            high += max(coeff*approx,coeff*(approx+1))
        return low,high

    def __lt__(self, value):
        delta = self-value
        if not (delta.a or delta.b or delta.c):
            return False
        scale=16
        while True:
            low,high=delta.bounds(scale)
            if high<0 or low>0:
                return high<0
            scale*=scale

    def floor(self):
        if self.b==self.c==0:
            return self.a
        scale=16
        while True:
            lo,hi=self.bounds(scale)
            if lo//scale==hi//scale:
                return lo//scale
            scale*=scale


def lift(value):
    return value if isinstance(value,Scalar) else Scalar(value)


ZERO,ALPHA,XI=Scalar(),Scalar(-1,1,0),Scalar(-1,0,1)


def queue(w,service,gap,zero):
    return tuple(sorted((max(zero,w[0]+service-gap),max(zero,w[1]-gap))))


def block(length,depth,start):
    partial=[ZERO]
    for i in range(1,depth+1):
        turn=XI+ALPHA*i
        partial.append(turn-turn.floor()-XI)
    partial+=list(reversed(partial[:-1]))
    partial += [ZERO]*(length//2+1-len(partial))
    assert len(partial)==length//2+1
    w=(ZERO,start)
    ideal=(ZERO,2+XI)
    slack=ZERO
    alphabet=set()
    for i,(before,after) in enumerate(zip(partial,partial[1:])):
        s=after-before
        d=2-s
        operations=[(d+4,d),(lift(7),lift(5))]
        if i==0 and length%2:
            operations.insert(1,(lift(1),lift(1)))
        for k,(service,gap) in enumerate(operations):
            w=queue(w,service,gap,ZERO)
            ideal=queue(ideal,service,gap,ZERO)
            slack+=service-gap*2
            alphabet.add((service,gap))
            assert all(x.c==0 for x in w)
            assert any(x.c==1 for x in ideal)
            expected=(ZERO,2+XI+after) if k==len(operations)-1 else (XI+after,lift(4-k))
            assert ideal==expected
    assert slack==lift(-(length//2)-(length%2))
    assert w==(ZERO,max(start,2-min(partial[1:])))
    return alphabet


def rational_check():
    zero=Q(0)
    for a in [Q(9,16),Q(11,16),Q(45,64)]:
        for b in [zero,Q(1,2),a,Q(7,10)]:
            for extra in [False,True]:
                w=queue((zero,b),a+2,a,zero)
                assert w==(max(zero,b-a),2)
                if extra:
                    w=queue(w,Q(1,2),Q(1,2),zero)
                    assert w==(max(zero,b-a),Q(3,2))
                assert queue(w,a+3,Q(3),zero)==(zero,max(a,b))
    # Phase transition kernel. Every final transition into A independently refreshes the mark.
    for initial,lower in enumerate([Q(1,4),Q(1,8),Q(1,4)]):
        p=[Q(int(x==initial)) for x in range(3)]
        for _ in range(6):
            a,b,c=p
            p=[b/2+c,a,b/2]
        assert p[0]>=lower
    a,b,c=Q(2,5),Q(2,5),Q(1,5)
    assert (b/2+c,a,b/2)==(a,b,c)


def process_jobs(jobs, elapsed):
    work=list(jobs)
    while work and elapsed>=work[0]:
        elapsed-=work.pop(0)
    if work:
        work[0]-=elapsed
    return work


def jsq_check():
    schedules=0
    for r in [Q(21,8),Q(11,4),Q(23,8)]:
        for tick in range(57,64):
            probe=Q(tick,16)
            if probe==r+1:
                continue
            for extra in [False,True]:
                rows = ([(Q(0),Q(1,4)),(Q(1,2),Q(6))] if extra else [(Q(0),Q(6))])
                rows += [(Q(1),Q(1,2)),(Q(2),Q(1,2)),(probe,Q(1)),(Q(5),Q(7))]
                p,q=[r,Q(1),Q(7)],[]
                for i,(time,service) in enumerate(rows):
                    assert len(p)!=len(q)
                    if time==probe:
                        assert len(p)+len(q)==4+int(probe<r+1)
                    route_to_p=len(p)<len(q)
                    assert route_to_p==(time==probe or time==5)
                    (p if route_to_p else q).append(service)
                    gap=(rows[i+1][0] if i+1<len(rows) else 8)-time
                    p,q=process_jobs(p,gap),process_jobs(q,gap)
                assert (p,q)==([r,1,7],[])
                schedules+=1
    return schedules


if __name__=="__main__":
    alphabet=set()
    count=0
    for length in range(2,49):
        for depth in range(length//4+1):
            for start in [ZERO,lift(2),2+ALPHA,3-ALPHA]:
                alphabet.update(block(length,depth,start))
                count+=1
    assert len(alphabet)==7
    rational_check()
    print(f"{count} exact finite-alphabet block evaluations, seven input pairs, rational phase and minorization checks, {jsq_check()} strict JSQ block checks passed")
