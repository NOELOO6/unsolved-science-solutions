"""Verify signs of the second and fourth reduced traces on published boxes.

All intervals have integer endpoints in units of 10**-12. No float is used.
The coordinate centres are rounded from the Moczurad-Zgliczynski reports.
"""
from itertools import combinations
from fractions import Fraction
from math import isqrt

SCALE = 10**12
CENTRES = {
    5: {
        0: (-101925598, 0, 48076744, 0, 0, 0, 101925598, 0, -48076744, 0),
        3: (-73150086, 0, 0, -73150086, 0, 0, 73150086, 0, 0, 73150086),
        5: (-65914051, 18001392, -28072313, -71439928, 9876571, -14492727, 76757528, 0, 7352265, 67931263),
        6: (-52627648, 38236225, 20101973, -61867511, 20101973, 61867511, 65051351, 0, -52627648, -38236225),
        7: (-76098982, 46846353, -19024729, -67195363, 30506458, 2352935, 89362385, 0, -24745132, 17996076),
    },
    6: {
        0: (-110739743, 0, -62523387, 0, 62523387, 0, 20357517, 0, 110739743, 0, -20357517, 0),
        4: (-64309393, 7036896, -38862533, -57589880, 30591184, -57003469, 23742016, 35182983, 78044012, 0, -29205285, 72373470),
        5: (-45661578, 79088174, -45661578, -79088174, 36323215, 0, -18161608, -31456827, 91323157, 0, -18161608, 31456827),
        6: (-87297736, 0, 0, -73480280, 29588728, 0, 0, 73480280, 87297736, 0, -29588728, 0),
        7: (-67280651, 0, 33640325, -58266753, 33640325, 58266753, -33640325, 58266753, 67280651, 0, -33640325, -58266753),
        10: (-64736282, 0, -34866048, -60389767, 32368141, -56063265, 32368141, 56063265, 69732096, 0, -34866048, 60389767),
        12: (-59412703, 43165855, 22693633, -69843821, 22693633, 69843821, 0, 0, 73438139, 0, -59412703, -43165855),
        15: (-91081290, 41209836, -15109015, -70046399, 48564720, 1314253, 1360101, 6305519, 99970256, 0, -43704772, 21216791),
        16: (-61004924, 34797376, -56590451, -68940277, 32840537, -5937476, 11809956, 69231373, 89192158, 0, -16247275, -29150995),
    },
    7: {
        0: (-117858061, 0, 35910513, 0, 73861375, 0, 0, 0, -35910513, 0, 117858061, 0, -73861375, 0),
        5: (-49071001, 84993468, -49071001, -84993468, 48797721, 0, 0, 0, -24398860, -42260066, 98142003, 0, -24398860, 42260066),
        6: (-51964896, 82305102, -51964896, -82305102, 50889725, 0, 3665467, 0, -25157556, -40512003, 99689714, 0, -25157556, 40512003),
        7: (-73919756, 0, 36959878, -64016387, 36959878, 64016387, 0, 0, -36959878, -64016387, 73919756, 0, -36959878, 64016387),
        8: (-97701913, 0, 0, -74452249, 47717444, 0, 0, 0, 0, 74452249, 97701913, 0, -47717444, 0),
        10: (-73460388, 0, -25600417, -85399843, 41146066, 0, -4883632, 35078975, -4883632, -35078975, 93282420, 0, -25600417, 85399843),
        16: (-102326957, 36095183, -12221161, -71384319, 62268844, 826040, 21100365, 3062692, -18879855, 9907399, 108506536, 0, -58447771, 21493005),
        17: (-69630670, 38784459, -40830812, -70745699, 34633041, -59975732, 25480726, 22876333, 1214980, 79694343, 81682980, 0, -32550244, -10633703),
        19: (-70785245, 4046337, -46645994, -76311361, 36045006, -12756577, 33465024, 62506128, -7914737, -37407615, 89438653, 0, -33602706, 59923088),
        20: (-70006153, 30200443, -15135801, -81579845, 32777499, 40284428, 31903300, -38366887, -16923145, 74340671, 82972065, 0, -45587766, -24878810),
        21: (-76395431, 63126602, 15109622, -69878107, 49640164, 3141515, 4967809, 13810950, -36265305, 34041778, 99102118, 0, -56158977, -44242738),
        22: (-62213693, 29960535, -15365513, -67320712, 43053211, 53987019, 43053211, -53987019, -15365513, 67320712, 69051989, 0, -62213693, -29960535),
        23: (-82805862, 24369486, 27626363, -66961725, 29768977, 6892828, 11112538, 77120544, -26611932, 15016928, 86317337, 0, -45407421, -56438061),
        24: (-59395808, 31535117, -10554385, -80714666, 28070410, 34432585, 28070410, -34432585, -10554385, 80714666, 83759566, 0, -59395808, -31535117),
    },
}


def integer(value):
    return (value*SCALE, value*SCALE)


def add(a, b):
    return (a[0]+b[0], a[1]+b[1])


def sub(a, b):
    return (a[0]-b[1], a[1]-b[0])


def times(k, a):
    return tuple(sorted((k*a[0], k*a[1])))


def mul(a, b):
    products = [x*y for x in a for y in b]
    return (min(products)//SCALE, -(-max(products)//SCALE))


def square(a):
    lo = 0 if a[0] <= 0 <= a[1] else min(x*x for x in a)
    hi = max(x*x for x in a)
    return (lo//SCALE, -(-hi//SCALE))


def reciprocal(a):
    assert a[0] > 0
    return (SCALE**2//a[1], -( -SCALE**2//a[0]))


def sqrt_interval(a):
    assert a[0] >= 0
    return (isqrt(a[0]*SCALE), isqrt(a[1]*SCALE)+1)


def force_and_hessian(n, coords):
    dim = 2*n
    H = [[integer(0) for _ in range(dim)] for _ in range(dim)]
    force = coords.copy()
    for i,j in combinations(range(n),2):
        delta = [sub(coords[2*i+s], coords[2*j+s]) for s in range(2)]
        rr = add(square(delta[0]), square(delta[1]))
        invrr = reciprocal(rr)
        scale = reciprocal(times(n,mul(rr,sqrt_interval(rr))))
        for a in range(2):
            term = mul(scale,delta[a])
            force[2*i+a] = sub(force[2*i+a],term)
            force[2*j+a] = add(force[2*j+a],term)
        for a in range(2):
            for b in range(2):
                numerator = sub(times(3,mul(mul(delta[a],delta[b]),invrr)),integer(int(a==b)))
                value = mul(scale,numerator)
                for base in (i,j):
                    x,y = 2*base+a, 2*base+b
                    H[x][y] = add(H[x][y],value)
                for left,right in ((i,j),(j,i)):
                    x,y = 2*left+a, 2*right+b
                    H[x][y] = sub(H[x][y],value)
    return force,H


def inverse(mid):
    dim=len(mid)
    a=[[Fraction(v) for v in row]+[Fraction(i==j) for j in range(dim)]
       for i,row in enumerate(mid)]
    for i in range(dim):
        pivot=next(j for j in range(i,dim) if a[j][i])
        a[i],a[pivot]=a[pivot],a[i]
        d=a[i][i]
        a[i]=[v/d for v in a[i]]
        for j in range(dim):
            if j!=i:
                c=a[j][i]
                a[j]=[v-c*w for v,w in zip(a[j],a[i])]
    return [row[dim:] for row in a]


def enclose(n,row):
    """Contraction test for F=0 with the penultimate body's y fixed."""
    rad = SCALE//10**8
    centre = [(v*rad,v*rad) for v in row]
    boxes = [(a-rad,b+rad) for a,b in centre]
    force,_ = force_and_hessian(n,centre)
    _,H = force_and_hessian(n,boxes)
    dim=2*n
    fixed=2*(n-2)+1
    assert boxes[fixed-1][0]>0
    force[fixed]=centre[fixed]
    jac=[[add(H[i][j],integer(int(i==j))) if i!=fixed else integer(int(j==fixed))
          for j in range(dim)] for i in range(dim)]
    approx = inverse([[Fraction(a+b,2*SCALE) for a,b in r] for r in jac])
    C=[[(v,v) for v in (round(q*SCALE) for q in r)] for r in approx]
    for i in range(dim):
        offset=integer(0)
        row_norm=0
        for k in range(dim):
            offset=add(offset,mul(C[i][k],force[k]))
        for j in range(dim):
            v=integer(int(i==j))
            for k in range(dim):
                v=sub(v,mul(C[i][k],jac[k][j]))
            row_norm+=max(abs(x) for x in v)
        assert max(abs(x) for x in offset)*SCALE+rad*row_norm<rad*SCALE
    moment=integer(0)
    for a in boxes:
        moment=add(moment,square(a))
    return H,moment


def traces(n, H):
    trace = integer(0)
    norm_sq = integer(0)
    for i,entries in enumerate(H):
        trace = add(trace,entries[i])
        for entry in entries:
            norm_sq = add(norm_sq,square(entry))
    t2 = add(times(2,trace),integer(6-4*n))
    t4 = add(sub(times(2,norm_sq),times(12,trace)),integer(4*n-6))
    return t2,t4


def main():
    for n,total in ((5,5),(6,9),(7,14)):
        classes = CENTRES[n]
        assert len(classes)==total
        moments=[]
        for pos,row in classes.items():
            assert len(row)==2*n
            H,moment=enclose(n,row)
            assert all(b<moment[0] or moment[1]<a for a,b in moments)
            moments.append(moment)
            t2,t4=traces(n,H)
            assert t2[0]>0 or t4[1]<0, (n,pos,t2,t4)
            if t2[0]>0:
                print(f'n={n}, report {pos}: T2 >= {t2[0]}/{SCALE}')
            else:
                print(f'n={n}, report {pos}: T4 <= {t4[1]}/{SCALE}')


if __name__ == '__main__':
    main()
