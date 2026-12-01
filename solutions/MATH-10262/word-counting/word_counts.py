"""Weighted clique counts from any word and independent-set counts from double words.

A weight z for every letter evaluates the corresponding size polynomial at z.
Integer, rational and other ordinary commutative-ring weights are supported.
"""
from collections import Counter


def uniformize(word):
    word = list(word)
    counts = Counter(word)
    k = max(counts.values(), default=0)
    while counts and min(counts.values()) < k:
        prefix = [u for u in dict.fromkeys(word) if counts[u] < k]
        word = prefix + word
        counts.update(prefix)
    return word


def clique_counts(word, weights=None):
    """Return weighted sums for all cliques and for globally maximal cliques."""
    word = uniformize(word)
    if not word:
        return 1, 1
    vertices = list(dict.fromkeys(word))
    rank = {v: i for i, v in enumerate(vertices)}
    w = {v: 1 for v in vertices} if weights is None else weights
    total, maximal = 1, 0
    for v in vertices:
        start = word.index(v)
        gaps = []
        for u in word[start:] + word[:start]:
            if u == v:
                gaps.append([])
            else:
                gaps[-1].append(u)
        counts = [Counter(g) for g in gaps]
        neighbors = [u for u in gaps[0] if all(c[u] == 1 for c in counts)]
        positions = [{u: i for i,u in enumerate(g)} for g in gaps]
        before = {u: {z for z in neighbors if all(p[z] < p[u] for p in positions)}
                  for u in neighbors}
        after = {u: {z for z in neighbors if u in before[z]} for u in neighbors}
        all_end, saturated = {}, {}
        if not neighbors:
            maximal += w[v]
        total += w[v]
        for u in neighbors:  # first gap is a linear extension
            if rank[u] <= rank[v]:
                all_end[u] = saturated[u] = 0
                continue
            all_end[u] = w[u] * (1 + sum(all_end[z] for z in before[u]))
            covers = [z for z in before[u] if not (after[z] & before[u])]
            saturated[u] = w[u] * (int(not before[u]) + sum(saturated[z] for z in covers))
            total += w[v] * all_end[u]
            if not after[u]:
                maximal += w[v] * saturated[u]
    return total, maximal


def double_word_independent(word, weights=None):
    """Evaluate the independent-set polynomial with one optional activity per chord."""
    positions = {}
    for i, u in enumerate(word):
        positions.setdefault(u, []).append(i)
    if any(len(pair) != 2 for pair in positions.values()):
        raise ValueError('each letter must occur exactly twice')
    w = {u: 1 for u in positions} if weights is None else weights
    size = len(word)
    table = [[1]*(size+1) for _ in range(size+1)]
    for i in range(size-1,-1,-1):
        a,b = positions[word[i]]
        for j in range(i+1,size+1):
            table[i][j] = table[i+1][j]
            if i==a and b<j:
                table[i][j] += w[word[i]]*table[i+1][b]*table[b+1][j]
    return table[0][size]


def add_private_leaves(word):
    """Letters become (0,x); their new private neighbors are (1,x)."""
    counts, occurrences = Counter(word), Counter()
    if counts and (len(set(counts.values())) != 1 or min(counts.values())<2):
        raise ValueError('a uniform word of multiplicity at least two is required')
    result = []
    for u in word:
        occurrences[u] += 1
        i = occurrences[u]
        if i==1:
            result.append((1,u))
        result.append((0,u))
        if i<counts[u]:
            result.append((1,u))
    return result
