"""Finite exact checks for adaptive transcript bounds and the interval decoder."""
from fractions import Fraction as Q
from itertools import product, permutations


def transcript(mask, value, salt):
    history = ()
    for i,rare in enumerate(mask):
        # Threshold and residue depend on previous responses. Given a zero
        # input, this step may still answer one, but contributes no branching.
        x = value if rare else 0
        score = sum((h+1)*b for h,b in enumerate(history))
        query = (x*(i+3)+score+salt) % (5+i)
        history += (int(query < (score+i+salt)%(5+i)),)
    return history


def prefix(intervals):
    low, high = Q(-1),Q(1)
    for left,right in intervals:
        candidate = max(low,left),min(high,right)
        if candidate[0]>candidate[1]:
            break
        low, high = candidate
    return (low+high)/2


def check_capacity():
    checks = 0
    for n in range(1,8):
        for salt in (0,2,7):
            capacities = {}
            for mask in product((False,True),repeat=n):
                outputs = {transcript(mask,j,salt) for j in range(1,24)}
                assert len(outputs)<=2**sum(mask)
                capacities[mask] = len(outputs)
                checks+=1
            for p in (Q(1,7),Q(1,3),Q(2,5)):
                weights = {mask:p**sum(mask)*(1-p)**(n-sum(mask)) for mask in capacities}
                assert sum(weights.values())==1
                bound = sum(weights[m]*2**sum(m) for m in weights)
                assert bound==(1+p)**n
                assert sum(weights[m]*capacities[m] for m in weights)<=bound
    return checks


def check_decoder():
    truth=Q(1,4)
    valid=[(Q(-1),Q(2,5)),(Q(0),Q(1,3)),(Q(1,5),Q(3,10))]
    other=[(Q(-1),Q(-1,2)),(Q(1,6),Q(1,5)),(Q(1,2),Q(3,4))]
    count=0
    for n in range(1,4):
        for active in permutations(valid,n):
            for rest in permutations(other):
                chosen=prefix(active+rest)
                for a,b in active:
                    assert abs(chosen-truth)<=b-a
                count+=1
    return count


def check_rare_family():
    # alpha=2^-60 gives rational locations for p=6/5,3/2,5/3.
    alpha=Q(1,2**60)
    means=[]
    for num,den in ((6,5),(3,2),(5,3)):
        atom=Q(2**(60*den//num),2)
        assert atom**num*alpha**den==Q(1,2)**num
        mean=atom*alpha
        assert mean<=Q(1,2)
        means.append(mean)
    for large,small in zip(means,means[1:]):
        assert large>=4*small and large-large/4>small+small/4


if __name__=="__main__":
    check_rare_family()
    print(f"{check_capacity()} adaptive mask/strategy examples; "
          f"{check_decoder()} prefix decoder cases; three exact exponents")
