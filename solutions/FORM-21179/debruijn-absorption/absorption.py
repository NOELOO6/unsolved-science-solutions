"""Decide absorption of size at most k without scanning the n vertices."""
from math import gcd


def deviations(count, total, positive_budget):
    """Integer tuples of the given sum, with bounded total positive part."""
    if count == 0:
        if total == 0:
            yield ()
        return
    if count == 1:
        if max(0,total) <= positive_budget:
            yield (total,)
        return
    for first in range(total-positive_budget,positive_budget+1):
        for rest in deviations(count-1,total-first,positive_budget-max(0,first)):
            yield (first,)+rest


def has_absorbant(n,d,k):
    if not (2 <= d <= n and k >= 0):
        raise ValueError("Require 2 ≤ d ≤ n and k ≥ 0.")
    if n <= k*d:
        return True
    if n > k*(d+1):
        return False

    g = gcd(n,d)
    order, width = n//g, d//g
    shift_divisor = gcd(order,d-1)
    for count in range(max(1,(n-k+d-1)//d),k+1):
        excess = order-count*width
        for changes in deviations(count,excess,k//g):
            if min(changes) <= -width:
                continue
            # Cyclic rotations give the same placement after a block shift.
            if any(changes[i:]+changes[:i] < changes for i in range(1,count)):
                continue
            blocks, holes = [], []
            pos = 0
            for change in changes:
                blocks.append(pos)
                holes.extend(range(pos+1,pos+1+max(change,0)))
                pos += width+change
            assert pos==order and holes
            # slot_images maps a block-start residue to all eligible source slots.
            slot_images = {}
            for i,block in enumerate(blocks):
                for offset in range(g):
                    image = (d*block+width*offset)%order
                    slot_images.setdefault(image,[]).append(i)
            for image in slot_images:
                shift = (holes[0]-image)%order
                if shift%shift_divisor:
                    continue
                touched = set()
                for hole in holes:
                    forced = slot_images.get((hole-shift)%order,())
                    if len(forced)!=g:
                        break
                    touched.update(forced)
                else:
                    if g*len(holes)+count-len(touched) <= k:
                        return True
    return False


def domination(n,d):
    k=(n+d)//(d+1)
    return k+int((d+1)*k-n < k%gcd(n,d-1))


def equal_numbers(n,d):
    k=domination(n,d)
    return has_absorbant(n,d,k) and not has_absorbant(n,d,k-1)
