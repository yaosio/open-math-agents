"""Finite-state overapproximation of all n for two ascending strips.
Only exact rational local transition feasibility; slopes can vary across
moves within a chamber, so a surviving path may be spurious.
No n parameter. State stores prefix and suffix closure sets; repeats
saturate, and visited finite states prevent unbounded search.
"""
from functools import lru_cache
from collections import deque,Counter
from itertools import product
import time,json,argparse
from rank_strip_automata import build,S
from integer_transversal import solve,verify
AL=(1<<25)-1;SM=sum(1<<(5*x+y) for x in range(4) for y in range(4))
HU={k:sum(1<<i for i,(x,y) in enumerate(S) if y>=k) for k in (1,2,4)}
HD={k:sum(1<<i for i,(x,y) in enumerate(S) if y+k<5) for k in (1,2,4)}
@lru_cache(None)
def up(v):
    for k in (1,2,4):v|=(v<<k)&HU[k]
    for k in (5,10,20):v|=v<<k
    return v&AL
@lru_cache(None)
def down(v):
    for k in (1,2,4):v|=(v>>k)&HD[k]
    for k in (5,10,20):v|=v>>k
    return v&AL

@lru_cache(None)
def blocked(C,P,R):
    v=[i for i in range(25) if C>>i&1]
    if len(v)<3:return False
    par={i:i for i in v}
    def root(x):
        while par[x]!=x:par[x]=par[par[x]];x=par[x]
        return x
    for i,a in enumerate(v):
        x,y=S[a]
        for b in v[:i]:
            u,w=S[b];m=5*min(x,u)+min(y,w);M=5*max(x,u)+max(y,w)
            if P>>m&1 and R>>M&1:par[root(a)]=root(b)
    comps={}
    for a in v:comps.setdefault(root(a),[]).append(S[a])
    return any(not verify(Q,solve(Q)) for Q in comps.values() if len(Q)>=3)

def check(A,B,limit=30,certificate=False):
    start=time.monotonic()
    W=len(B['masks']);M=len(A['masks'])*W
    mask=[AL^(a|b) for a in A['masks'] for b in B['masks']]
    nex=[tuple(i*W+j for i in A['next'][a] for j in B['next'][b]) for a in range(len(A['masks'])) for b in range(W)]
    # Possible future Down closure after the current rank. DAG except self loops.
    Rafter=[None]*M
    for i in range(M-1,-1,-1):
        P={AL} # may end current chain at this rank
        for j in nex[i]:
            if j!=i:P.update(down(mask[j]&r) for r in Rafter[j])
        if i in nex[i]:
            P.update(down(mask[i]&r) for r in list(P))
        Rafter[i]=tuple(sorted(P))
    candidates=[{} for _ in range(M)]
    for i,Ai in enumerate(mask):
        for r in Rafter[i]:candidates[i].setdefault(down(Ai&r),[]).append(r)
    # State before current rank: (state index, P, Q, Rprev, earlier length capped at 3)
    # Rprev is optional sentinel at start: all future candidates allowed.
    # For each choice Rafter, require Down(A & Rafter)=Rprev, then test local swap graph.
    # P/Q are Up of previous reachable sets; initial P5/P4 all ones.
    seen=set();stack=[];parent={}
    # Start anywhere. No rank history imposed by 'before board' offsets.
    for i in range(M):
        t=(i,AL,SM,-1,0);seen.add(t);stack.append(t);parent[t]=None
    count=Counter()
    while stack:
        if time.monotonic()-start>limit:
            return 'TIMEOUT',{'states':len(seen),'count':dict(count),'s':time.monotonic()-start}
        t=stack.pop();i,P,Q,Rprev,ell=t;U=mask[i]
        p1=up(P&U);q1=up(Q&U&SM)&SM
        options=Rafter[i] if Rprev==-1 else candidates[i].get(Rprev,())
        for R in options:
            count['R_options']+=1
            C=P&R&U
            if blocked(C,P,R):
                count['obstruction']+=1;continue
            ell1=min(3,ell+1)
            # end p-chain here, next state is extra rank p for p+1-chain.
            if ell1==3 and R==AL:
                for j in nex[i]:
                    if not(mask[j]&q1&SM):
                        # reconstruct path of states, actual length not capped.
                        tr=[(i,R)];cur=t
                        while parent[cur] is not None:
                            prev,r=parent[cur];tr.append((prev[0],r));cur=prev
                        tr.reverse()
                        return 'SURVIVOR',{'path':tr,'extra':j,'p':len(tr),'count':dict(count),'states':len(seen),'s':time.monotonic()-start}
            # choose next rank, Rprev of next equals R.
            for j in nex[i]:
                if R not in candidates[j]:continue
                q=(j,p1,q1,R,ell1)
                if q not in seen:
                    seen.add(q);stack.append(q);parent[q]=(t,R)
        count['processed']+=1
    return 'EXHAUSTED',{'states':len(seen),'count':dict(count),'s':time.monotonic()-start,**({'visited':sorted(seen)} if certificate else {})}

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--pair',nargs=2,type=int)
    ap.add_argument('--limit',type=float,default=30)
    ap.add_argument('--smoke',action='store_true')
    ap.add_argument('--certificate')
    args=ap.parse_args()
    Ps=build();cnt=Counter()
    if args.certificate:
        import gzip
        cert=gzip.open(args.certificate,'wt')
        cert.write(json.dumps({'profiles':Ps,'kind':'rank-strip-automata closure certificate v1'})+'\n')
    if args.pair:pairs=[tuple(args.pair)]
    elif args.smoke:pairs=[(0,0),(0,1),(16,16),(16,17),(0,16),(0,17)]
    else:pairs=[(i,j) for i in range(0,18,2) for j in range(18) if j%2 or j>=i]
    for i,j in pairs:
        status,result=check(Ps[i],Ps[j],args.limit,certificate=bool(args.certificate))
        if args.certificate:
            vis=result.pop('visited',None)
            cert.write(json.dumps({'pair':[i,j],'status':status,'visited':vis})+'\n')
        print(i,j,status,json.dumps(result),flush=True)
        cnt[status]+=1
    print(dict(cnt),flush=True)
    if args.certificate:cert.close()
