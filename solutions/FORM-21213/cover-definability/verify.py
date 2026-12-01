"""Enumerate preorders directly and reconstruct small genuine covers separately."""
from itertools import product


def bits(mask,n):
    return [i for i in range(n) if mask>>i & 1]


def verify(rows):
    n=len(rows)
    full=(1<<n)-1
    terminals={rows[x] for x in range(n) if all(rows[y]==rows[x] for y in bits(rows[x],n))}
    footprints=[{t for t in terminals if t&row} for row in rows]
    assert all(footprints)
    groups=[{t} for t in terminals]
    for foot in footprints:
        touching=[g for g in groups if foot&g]
        groups=[g for g in groups if not (foot&g)]+[set.union(*touching)]
    common=2**len(groups)
    transient=n-sum(t.bit_count() for t in terminals)
    counts=[0,0,0,0]
    profiles={}
    for X in range(1<<n):
        upper=sum(1<<x for x,row in enumerate(rows)
                  if any(not (rows[y]&~X) for y in bits(row,n)))
        lower=sum(1<<x for x,row in enumerate(rows)
                  if all(rows[y]&X for y in bits(row,n)))
        inside={t for t in terminals if not (t&~X)}
        hit={t for t in terminals if t&X}
        assert upper==sum(1<<x for x,s in enumerate(footprints) if s&inside)
        assert lower==sum(1<<x for x,s in enumerate(footprints) if s<=hit)
        status=(frozenset(inside),frozenset(hit))
        profiles[status]=profiles.get(status,0)+1
        counts[0]+=upper==lower
        counts[1]+=upper==X
        counts[2]+=lower==X
        counts[3]+=upper==lower==X
    assert counts==[common*(1<<transient),2**len(terminals),2**len(terminals),common]
    for (inside,hit),number in profiles.items():
        expected=1<<transient
        for t in hit-inside:
            expected*=2**t.bit_count()-2
        assert number==expected
    return 1<<n


def main():
    preorders=inputs=covers=0
    for n in range(1,5):
        row_choices=[[mask for mask in range(1<<n) if mask>>x&1] for x in range(n)]
        for rows in product(*row_choices):
            if any(rows[y]&~rows[x] for x in range(n) for y in bits(rows[x],n)):
                continue
            inputs+=verify(rows)
            preorders+=1
        if n>3:
            continue
        for choice in range(1<<(2**n-1)):
            blocks=[i+1 for i in range(2**n-1) if choice>>i&1]
            rows=[]
            for x in range(n):
                containing=[f for f in blocks if f>>x&1]
                if not containing:
                    break
                row=(1<<n)-1
                for b in containing:
                    row &= b
                rows.append(row)
            if len(rows)==n:
                verify(rows)
                covers+=1
    print(f"{preorders} labeled preorders, {inputs} raw subset tests and {covers} independently reconstructed covers passed.")


if __name__=="__main__":
    main()
