"""Replay FCFS scheduling traces and independently test two-wait optimization."""
from itertools import product
from random import Random
from trace_bounds import two_waits

def schedule(jobs,policy):
    """Job = (core,priority,release,A,E,R). Resolve equal priorities by input order.
    Collect same-time completions and releases before dispatch; simultaneous new
    core requests enter FCFS order by core number. Positive exact costs only.
    """
    cores=sorted(set(x[0] for x in jobs))
    queued={i:[] for i in cores}
    state={i:('idle',None,None) for i in cores}
    req=[]
    seen=set()
    owner=None
    t=0
    done={}
    trace=[]
    def grant(i):
        nonlocal owner
        ph,j,_=state[i]
        if ph=='A?':
            j=min(queued[i],key=lambda q:(jobs[q][1],jobs[q][2],q))
            queued[i].remove(j)
            ph='A'
        else:
            assert ph=='R?'
            ph='R'
        cost=jobs[j][3 if ph=='A' else 5]
        state[i]=(ph,j,t+cost)
        owner=i
        trace.append((t,t+cost,i,j,ph))
    while len(done)<len(jobs):
        times=[j[2] for i,j in enumerate(jobs) if i not in seen]
        times.extend(end for ph,j,end in state.values() if end is not None)
        assert times
        t=min(times)
        retained=None
        for i in cores:
            ph,j,end=state[i]
            if end!=t:
                continue
            if ph=='E':
                state[i]=('R?',j,None)
            else:
                assert owner==i
                owner=None
                if ph=='A':
                    state[i]=('E',j,t+jobs[j][4])
                else:
                    done[j]=t
                    state[i]=('idle',None,None)
                    retained=i
        for j,(i,pr,r,a,e,rr) in enumerate(jobs):
            if r==t and j not in seen:
                queued[i].append(j)
                seen.add(j)
        for i in cores:
            if state[i][0]=='idle' and queued[i]:
                state[i]=('A?',None,None)
            if state[i][0] in ('R?','A?') and i not in req:
                req.append(i)
        if retained is not None and policy=='dedicated' and state[retained][0]=='A?':
            req.remove(retained)
            grant(retained)
        elif owner is None and req:
            grant(req.pop(0))
    return done,trace

def fair_family(k):
    # U,V on core one; the tagged J first arrives one time unit into U.R.
    return [(1,0,0,1,1,k),(1,1,3,k,1,k),(0,0,3,1,1,1)]

def dedicated_family(k):
    # H outranks J; W starts one time unit before H's restitution request.
    return [(0,0,0,1,k+4,2),(0,1,0,1,k+4,1),(1,0,k+4,k,1,k)]

def check_trace_optimizer():
    rng=Random(73939)
    bounds=0
    for _ in range(160):
        # Polytope in 3 free times and a reference fixed at 0. A non-strict
        # integer ordering box makes the closed-polytope grid exhaustive for
        # linear objectives (integral difference constraints). Enumerate the
        # strict feasible points on a quarter-grid too.
        witness=sorted(rng.sample(range(1,16),3))
        v=[0]+witness
        arcs=[(0,i,4,False) for i in (1,2,3)]+[(i,i-1,0,False) for i in (1,2,3)]
        for _ in range(5):
            i,j=rng.sample(range(4),2)
            limit=(v[j]-v[i]+3)//4 + rng.randrange(2)
            strict=v[j]-v[i]<4*limit and bool(rng.randrange(2))
            arcs.append((i,j,limit,strict))
        optimum,attained=two_waits(4,arcs,(0,1),(2,3))
        def good(x,closed,scale):
            return all(x[j]-x[i] <= scale*b - int(s and not closed) for i,j,b,s in arcs)
        closed=max(i+k-j for i,j,k in product(range(5),repeat=3) if good([0,i,j,k],True,1))
        assert optimum==closed
        # Four timestamp variables suffice: after multiplying constants by four,
        # replacing each strict arc by an integer slack of one preserves
        # feasibility (inspect each simple cycle of length at most four).
        found=any(good([0,i,j,k],False,4) and i+k-j==4*optimum
                  for i in range(17) for j in range(i,17) for k in range(j,17))
        assert attained==found
        bounds+=1
    return bounds

if __name__=='__main__':
    checks=0
    for k in range(3,34):
        for jobs,idx,policy,threshold,bad in [
                (fair_family(k),2,'fair',3+2*k,1+3*k),
                (dedicated_family(k),1,'dedicated',3*k+13,4*k+12)]:
            safe,_=schedule(jobs,policy)
            other,_=schedule(jobs,'fair' if policy=='dedicated' else 'dedicated')
            assert safe[idx]-jobs[idx][2]<=threshold<bad==other[idx]-jobs[idx][2]
            checks+=1
    rng=Random(21939)
    for k in (3,5,8,11):
        for _ in range(160):
            jobs=[(i,p,rng.randrange(5*k+10),rng.randint(1,a),rng.randint(1,e),rng.randint(1,z))
                  for i,p,r,a,e,z in dedicated_family(k)]
            done,_=schedule(jobs,'dedicated')
            assert all(done[i]-jobs[i][2]<=3*k+13 for i in (0,1))
            checks+=1
    from tick_exact import analyze
    ts=[dict(core=c,T=t,D=d,A=[1,a],E=[1,e],R=[1,r]) for c,t,d,a,e,r
        in [(0,9,9,1,1,1),(0,11,11,1,1,1),(1,12,12,1,1,2)]]
    for policy,worst in [('fair',[7,8,6]),('dedicated',[6,7,6])]:
        result=analyze(ts,policy)
        assert result['safe'] and result['worst_responses']==worst
        print(policy,result)
    print(checks,'schedule comparisons;',check_trace_optimizer(),'bounded difference polytopes')
