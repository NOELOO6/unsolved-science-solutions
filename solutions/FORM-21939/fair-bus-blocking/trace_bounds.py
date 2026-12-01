"""Sharp bounds for two waits on one feasible bounded difference-constraint trace.
An arc (u,v,b,strict) means time[v]-time[u] < b (strict) or <= b.
A bound is stored as (integer value, 0 for closed or -1 for strict).
"""
def closure(n, arcs):
    d=[[None]*n for _ in range(n)]
    for i in range(n):
        d[i][i]=(0,0)
    def insert(i,j,candidate):
        if d[i][j] is None or candidate<d[i][j]:
            d[i][j]=candidate
    for i,j,b,strict in arcs:
        insert(i,j,(b,-int(strict)))
    for k in range(n):
        for i in range(n):
            if d[i][k] is None:
                continue
            for j in range(n):
                if d[k][j] is not None:
                    insert(i,j,(d[i][k][0]+d[k][j][0],min(d[i][k][1],d[k][j][1])))
    return None if any(d[i][i]<(0,0) for i in range(n)) else d

def two_waits(n, arcs, first, second):
    d=closure(n,arcs)
    if d is None:
        raise ValueError('infeasible event word')
    a,b=first
    c,e=second
    if any(d[i][j] is None for i in (a,c) for j in (a,c,b,e)):
        raise ValueError('timestamps need a bounded common window')
    direct=[(a,b),(c,e)]
    crossed=[(a,e),(c,b)]
    pair=min([direct,crossed],key=lambda pairs:sum(d[i][j][0] for i,j in pairs))
    answer=sum(d[i][j][0] for i,j in pair)
    tight=[(j,i,-d[i][j][0],False) for i,j in pair]
    return answer,closure(n,list(arcs)+tight) is not None
