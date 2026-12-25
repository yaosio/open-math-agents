"""Search in distance-label space, not action set space. Saturation maps each
potential to the maximal compatible rule set; independently recover BFS ranks.
This is heuristic unless complete family explicitly enumerated.
"""
import random,collections,itertools,time,json,sys
from rank_sat import BASE,bfs,outlit
N=128;n=7
actions=[(p,e) for p in range(2*n) for e in range(2*n)if p!=e]
allmask=(1<<len(actions))-1
ix={a:i for i,a in enumerate(actions)}
edges=[]
for u in range(N):
    for i in range(n):
        v=u^(1<<i);e=2*i+(v>>i&1)
        m=sum(1<<ix[(2*j+(u>>j&1),e)]for j in range(n))
        edges.append((u,v,m))
def potential(acts):
    d,g,_=bfs(n,acts)
    return [d.get(u,N-2+u.bit_count()%2)for u in range(N)],d[g]
def saturated(r):
    forbidden=0
    for u,v,m in edges:
        if r[v]>r[u]+1:forbidden|=m
    return allmask^forbidden
def getacts(mask):
    return [a for i,a in enumerate(actions) if mask>>i&1]
def eval_mask(mask):
    r,score=potential(getacts(mask))
    return r,score
def key(r):
    return bytes(r)
def mut(r):
    # Rank perturbation: move a state by one parity unit, swap ranks of
    # same-parity states, or stretch a pattern-restricted slice.
    for u in range(1,N):
        for d in (-6,-4,-2,2,4,6):
            if 0<=r[u]+d<N:
                q=r.copy();q[u]+=d;yield q
    for u in range(1,N):
        for v in range(u+1,N):
            if u.bit_count()%2==v.bit_count()%2 and r[u]!=r[v]:
                q=r.copy();q[u],q[v]=q[v],q[u];yield q
    for i in range(n):
        for b in (0,1):
            for threshold in range(1,max(r)+1):
                for d in (-2,2):
                    q=[min(N-2+u.bit_count()%2,max(u.bit_count()%2,rr+d)) if u and u>>i&1==b and rr>=threshold else rr for u,rr in enumerate(r)]
                    if q!=r:yield q
def main():
    start=time.monotonic();r,score=potential(BASE);print('initial',score,'saturated actions',saturated(r).bit_count(),flush=True)
    seen=set();hist=collections.Counter();best=score;best_masks=[]
    for q in mut(r):
        a=saturated(q)
        if a in seen:continue
        seen.add(a);rr,s=eval_mask(a);hist[s]+=1
        if s>=best:
            if s>best:best=s;best_masks=[]
            best_masks.append(a)
            if s>=51:
                acts=getacts(a);d,g,_=bfs(n,acts);assert d[g]>=51
                print('FOUND',d[g],g,'actions',len(acts),flush=True)
                with open('answer-potential.txt','w')as f:
                    print('vars 7',file=f)
                    for p,e in acts:print('action',outlit(p),outlit(e),file=f)
                    print('start 0000000',file=f);print('goal',format(g,'07b')[::-1],file=f)
                break
    print('distinct actions',len(seen),'histogram',sorted(hist.items()),'best',best,'best_count',len(best_masks),'sec',time.monotonic()-start,flush=True)
    with open('potential-neighborhood.json','w')as f:json.dump({'hist':dict(hist),'best':best,'masks':best_masks},f)
if __name__=='__main__':main()
