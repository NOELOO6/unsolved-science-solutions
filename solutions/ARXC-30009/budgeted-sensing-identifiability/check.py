"""Compare transcript probabilities and Bayes decisions with exact rational arithmetic."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, prod


def parity(z, mask):
    return (-1)**((z & mask).bit_count() % 2)


masks = (1, 2, 3)
gamma = (F(1,2), F(3,5), F(4,5))


def likelihood(actions, outputs, sign):
    prob = F(0)
    for z in range(4):
        prob += prod((1 + y * (sign if a == 2 else 1) * parity(z,masks[a]) * gamma[a])/2
                     for a,y in zip(actions, outputs))/4
    return prob


def moment(word, sign):
    mask = 0
    for a in word:
        mask ^= masks[a]
    return int(mask==0)*prod(gamma[a]*(sign if a==2 else 1) for a in word)


def walsh(actions, outputs, sign):
    total = F(0)
    for k in range(len(actions)+1):
        for subset in combinations(range(len(actions)),k):
            total += prod(outputs[i] for i in subset)*moment([actions[i] for i in subset],sign)
    return total / 2**len(actions)


tests = 0
for n in range(1,4):
    for actions in product(range(3),repeat=n):
        for outputs in product((-1,1),repeat=n):
            for sign in (-1,1):
                assert likelihood(actions,outputs,sign)==walsh(actions,outputs,sign)
                tests += 1
            if len(set(actions))<3:
                assert likelihood(actions,outputs,-1)==likelihood(actions,outputs,1)

adaptive = 0
for first in range(3):
    for mode in range(12):
        variation = 0
        for ys in product((-1,1),repeat=3):
            second = (first+1+int(ys[0]>0)*(mode%3))%3
            last = (second+1+(mode//3)*int(ys[1]>0))%3
            word = (first,second,last)
            variation += abs(likelihood(word,ys,-1)-likelihood(word,ys,1))/2
        assert variation <= prod(gamma)
        if mode==0:
            assert variation==prod(gamma)
        adaptive += 1

for n in range(1,10):
    p = (1-prod(gamma))/2
    exact = sum(min((p**k)*(1-p)**(n-k), (p**(n-k))*(1-p)**k)*comb(n,k)/2
                for k in range(n+1))
    by_majority = sum(comb(n,k)*p**k*(1-p)**(n-k)*(F(1,2) if 2*k==n else int(2*k>n))
                      for k in range(n+1))
    assert exact == by_majority
print(tests, 'exact cylinder comparisons,', adaptive, 'adaptive decision trees, 9 minimax risk identities')
