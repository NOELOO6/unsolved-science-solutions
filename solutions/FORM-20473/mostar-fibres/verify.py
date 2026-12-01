"""Independent Mostar certificates; optionally check emitted SMT using --solver PATH."""
import argparse
from collections import deque
from itertools import product
import subprocess
from fibre import emit

WITNESSES={0:'EFz_',2:'FCxv?',4:'G?qrd_',6:'EEzo',7:'FEhv?',8:'EQyw',
           9:'FCpuo',10:'EEno',11:'FCZN_',12:'EC~o',13:'EEuw',14:'EEjw',
           15:'F?zUo',16:'ECvw',17:'F?bno',18:'ECzw',19:'FCRTw',20:'F?o~o',
           21:'F?rdw',22:'F?bvo',23:'F?qjw'}

def decode(row):
    n=ord(row[0])-63
    bits=''.join(format(ord(x)-63,'06b') for x in row[1:])
    pairs=[(i,j) for j in range(1,n) for i in range(j)]
    return n,[e for e,b in zip(pairs,bits) if b=='1']

def weights(n, edges):
    adj=[[] for _ in range(n)]
    for a,b in edges:
        assert a!=b and b not in adj[a]
        adj[a].append(b)
        adj[b].append(a)
    d=[]
    for a in range(n):
        row={a:0}
        queue=deque([a])
        while queue:
            b=queue.popleft()
            for v in adj[b]:
                if v not in row:
                    row[v]=row[b]+1
                    queue.append(v)
        assert len(row)==n
        d.append(row)
    result=[]
    for a,b in edges:
        first=sum(d[a][i]<d[b][i] for i in range(n))
        second=sum(d[b][i]<d[a][i] for i in range(n))
        assert first-second==sum(d[b].values())-sum(d[a].values())
        result.append(abs(first-second))
    return result

def subdivide(core, lengths):
    n=1+max(max(e) for e in core)
    edges=[]
    for (a,b),length in zip(core,lengths):
        path=[a]+list(range(n,n+length-1))+[b]
        n+=length-1
        edges.extend(zip(path,path[1:]))
    return n,edges

def verify_solver(solver):
    cases=[
        ([(0,1)]*3,[(1,2,2),(2,2,2),(2,3,4)]),
        ([(0,0),(0,0)],[(3,3),(4,5)]),
        ([(0,0),(0,1),(1,1)],[(3,2,4),(4,1,3)]),
        ([(0,1),(1,2),(2,0),(0,1)],[(2,3,1,2)])]
    checks=0
    for core,vectors in cases:
        # Keep the actual declarations for weight, omitting target constraints.
        base=emit(core,0).split('(assert (forall')[0]
        queries=[]
        for lengths in vectors:
            n,edges=subdivide(core,lengths)
            expected=weights(n,edges)
            joined=' '.join(f'(distinct (weight {i}) {v})' for i,v in enumerate(expected))
            queries+=['(push)']+[f'(assert (= L{i} {v}))' for i,v in enumerate(lengths)]
            queries += [f'(assert (or {joined}))','(check-sat)','(pop)']
            checks+=1
        out=subprocess.run([solver,'-in'],input=base+'\n'.join(queries),text=True,
                           capture_output=True,check=True,timeout=15)
        assert out.stdout.split()==['unsat']*len(vectors),out.stdout
    core=[(0,1)]*3
    for m,expected in [(5,'unsat'),(6,'sat'),(7,'unsat')]:
        formula=emit(core,m).replace('(check-sat)',
              '(assert (and (= L0 2) (= L1 2) (= L2 2)))\n(check-sat)')
        out=subprocess.run([solver,'-in'],input=formula,text=True,capture_output=True,
                           check=True,timeout=15)
        assert out.stdout.strip()==expected,out.stdout
    return checks

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--solver')
    args=p.parse_args()
    assert set(WITNESSES)==set(range(24))-{1,3,5}
    for target,row in WITNESSES.items():
        n,edges=decode(row)
        assert len(edges)-n+1==4 and sum(weights(n,edges))==target
    # Interval-count kernel includes negative intercepts and exact equality.
    count=0
    for a,b,c,d in product(range(-2,3),repeat=4):
        for lo,hi in [(-3,4),(0,0),(3,2),(1,5)]:
            actual=sum(min(a+z,b-z)<min(c+z,d-z) for z in range(lo,hi+1))
            lp=min(hi,(b-a)//2,(d-a-1)//2)
            rp=max(lo,max((b-a)//2,(b-c)//2)+1)
            got=(max(0,lp-lo+1) if a<c else 0)+(max(0,hi-rp+1) if b<d else 0)
            assert actual==got
            count+=1
    for cycle in range(6,23):
        groups=[[i] for i in range(cycle)]
        groups[0].append(cycle)
        groups[cycle//2].append(cycle+1)
        edges=[(u,v) for i in range(cycle) for u in groups[i] for v in groups[(i+1)%cycle]]
        edges.append((0,cycle))
        assert len(edges)-(cycle+2)+1==4
        assert sum(weights(cycle+2,edges))==(12 if cycle%2==0 else 8)
    print('17 antipodal tetracyclic blowups;')
    print(len(WITNESSES),'tetracyclic witnesses;',count,'exact tent counts')
    if args.solver:
        print(verify_solver(args.solver),'edge-by-edge SMT comparisons and three fixed-fibre decisions')
