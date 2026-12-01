"""Exact all-sporadic search on an integer tick platform, from an empty system.
Input JSON is an array of tasks, ordered by priority (earlier is higher):
{"core":0,"T":12,"D":9,"A":[1,2],"E":[1,1],"R":[1,1]}.
Positive duration intervals include both endpoints. Simultaneous new requests
break FIFO ties by core number. Returns worst responses if the system is safe.
"""
import argparse
from collections import deque
from itertools import product
import json

IDLE=('-',-1,0,0)

def analyze(tasks, policy):
    if not tasks or policy not in ('fair','dedicated'):
        raise ValueError('need tasks and an access policy')
    for t in tasks:
        if min(t['T'],t['D'])<1 or t['core']<0:
            raise ValueError('core, period or deadline out of range')
        if any(not 1<=t[p][0]<=t[p][1] for p in 'AER'):
            raise ValueError('intervals must be positive and ordered')
    m=1+max(t['core'] for t in tasks)
    initial=((0,)*len(tasks),tuple(() for _ in tasks),(IDLE,)*m,())
    pending=deque([initial])
    visited={initial}
    worst=[0]*len(tasks)
    while pending:
        cool,waiting,phase,queue=pending.popleft()
        changes=[]
        keep=None
        phase=list(phase)
        for i,(p,j,age,left) in enumerate(phase):
            if p=='-' or left:
                continue
            if p=='A':
                changes.append((i,j,age,'E'))
            elif p=='E':
                phase[i]=('r',j,age,0)
            elif p=='R':
                worst[j]=max(worst[j],age)
                phase[i]=IDLE
                keep=i
        # A completion starts E on the same core; r is an outstanding R
        # request, a is a core request for its highest priority pending A.
        if any(x>=tasks[j]['D'] for j,q in enumerate(waiting) for x in q) or any(
                j>=0 and age>=tasks[j]['D'] for _,j,age,_ in phase):
            return {'safe':False,'states_seen':len(visited)}
        for releases in product(*[(False,True) if x==0 else (False,) for x in cool]):
            q=[list(q) for q in waiting]
            for j,yes in enumerate(releases):
                if yes:
                    q[j].append(0)
            local=list(phase)
            requests=list(queue)
            for i,(p,j,age,left) in enumerate(local):
                if p=='-' and any(q[j] and t['core']==i for j,t in enumerate(tasks)):
                    local[i]=('a',-1,0,0)
                if local[i][0] in ('a','r') and i not in requests:
                    requests.append(i)
            starts=list(changes)
            busy=any(p in ('A','R') and left>0 for p,j,age,left in local)
            if requests and not busy:
                owner=keep if policy=='dedicated' and keep is not None and local[keep][0]=='a' else requests[0]
                requests.remove(owner)
                p,j,age,_=local[owner]
                if p=='a':
                    j=next(j for j,t in enumerate(tasks) if t['core']==owner and q[j])
                    age=q[j].pop(0)
                    starts.append((owner,j,age,'A'))
                else:
                    starts.append((owner,j,age,'R'))
            ranges=[range(tasks[j][p][0],tasks[j][p][1]+1) for i,j,age,p in starts]
            for costs in product(*ranges):
                nextphase=list(local)
                for (i,j,age,p),length in zip(starts,costs):
                    nextphase[i]=(p,j,age,length)
                endphase=tuple((p,j,age+1 if j>=0 else 0,max(0,left-1)) for p,j,age,left in nextphase)
                state=(tuple(max(0,(t['T'] if yes else x)-1) for t,yes,x in zip(tasks,releases,cool)),
                       tuple(tuple(a+1 for a in row) for row in q),endphase,tuple(requests))
                if state not in visited:
                    visited.add(state)
                    pending.append(state)
    return {'safe':True,'worst_responses':worst,'states_seen':len(visited)}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('tasks')
    p.add_argument('policy',choices=['fair','dedicated'])
    args=p.parse_args()
    with open(args.tasks) as f:
        print(json.dumps(analyze(json.load(f),args.policy)))
