"""Exact signed-port compatibility for inverse smoothing, before geometry.

For six endpoints with their free original ports, enumerate all orders of a
new vertex relative to the endpoints, including coordinate equalities.
Route types are one link, 2/3 distinct-axis links, or repeated-axis U/S.
Domains are Cartesian boxes of symbolic coordinate ranks; intersect them
while finding a perfect correspondence to the new vertex's six ports.
This deliberately ignores other existing routes/vertices: UNSAT certifies
no lift keeping those endpoint ports, SAT is a necessary condition only.
"""
from itertools import product
from functools import lru_cache
from collections import Counter
import random,time

PORTS=tuple(product(range(3),(-1,1)))
ALL=63

def build(pos,ports):
    levels=[sorted({p[i] for p in pos}) for i in range(3)]
    size=tuple(2*len(l)+1 for l in levels)
    full=tuple((1<<k)-1 for k in size)
    p=[tuple(2*levels[i].index(x[i])+1 for i in range(3)) for x in pos]
    def half(i,k,sign):
        return (full[i]^((1<<(k+1))-1)) if sign>0 else ((1<<k)-1)
    boxes=[]
    for v,(a,sa) in zip(p,ports):
        options=[]
        for j,(b,sb) in enumerate(PORTS):
            if a!=b:
                vbox=list(full);vbox[a]=half(a,v[a],sa);vbox[b]=half(b,v[b],-sb)
                if all(vbox):options.append((j,tuple(vbox)))
            else:
                # Direct link or S route: opposing ports face each other.
                depth=full[a] if sa==sb else half(a,v[a],sa)
                if sa!=sb:
                    vbox=[1<<v[i] for i in range(3)];vbox[a]=depth
                    if all(vbox):options.append((j,tuple(vbox)))
                # Repeated axis a, distinct middle axis i, omitted axis k.
                for k in range(3):
                    if k==a:continue
                    i=3-a-k
                    vbox=list(full);vbox[a]=depth;vbox[k]=1<<v[k];vbox[i]^=1<<v[i]
                    if all(vbox):options.append((j,tuple(vbox)))
        boxes.append(options)
    return full,size,boxes

def fast(pos,ports,all_centers=False):
    full,size,boxes=build(pos,ports)
    nodes=0
    @lru_cache(None)
    def solve(remaining,used,domain):
        nonlocal nodes
        nodes+=1
        if not remaining:
            if not all_centers:return True
            return sum(1<<(a*size[1]*size[2]+b*size[2]+c)
                for a,b,c in product(*[[i for i in range(size[j]) if domain[j]>>i&1] for j in range(3)]))
        best=None
        for i in range(6):
            if not remaining>>i&1:continue
            viable=[]
            for j,b in boxes[i]:
                if used>>j&1:continue
                d=tuple(x&y for x,y in zip(domain,b))
                if all(d):viable.append((j,d))
            if not viable:return 0
            if best is None or len(viable)<len(best[1]):best=(i,viable)
        i,viable=best
        val=0
        for j,d in viable:
            ans=solve(remaining^(1<<i),used|(1<<j),d)
            if ans and not all_centers:return True
            val|=ans
        return val
    result=solve(63,0,full)
    return result,nodes

def baseline(pos,ports):
    full,size,boxes=build(pos,ports)
    mask=0;checks=0
    for a,b,c in product(*map(range,size)):
        checks+=1
        center=(1<<a,1<<b,1<<c)
        choices=[]
        for opts in boxes:
            ch=0
            for j,d in opts:
                if all(x&y for x,y in zip(center,d)):ch|=1<<j
            choices.append(ch)
        if not all(choices):continue
        reachable={0}
        for ch in sorted(choices,key=int.bit_count):
            reachable={m|1<<j for m in reachable for j in range(6) if ch>>j&1 and not m>>j&1}
            if not reachable:break
        if 63 in reachable:mask|=1<<(a*size[1]*size[2]+b*size[2]+c)
    return mask,checks

def controls(n=100):
    r=random.Random(776)
    samples=[]
    for i in range(n):
        p=[tuple(r.randrange(10) for _ in range(3)) for _ in range(6)]
        if len(set(p))<6:continue
        s=[r.choice(PORTS) for _ in range(6)]
        samples.append((p,s))
    t=time.perf_counter();a=[baseline(*q) for q in samples];tb=time.perf_counter()-t
    t=time.perf_counter();b=[fast(*q,all_centers=True) for q in samples];tf=time.perf_counter()-t
    assert all(x[0]==y[0] for x,y in zip(a,b))
    print(f'{len(samples)} identical complete compatibility sets; {sum(not x[0] for x in a)} impossible; '
          f'{sum(x[1] for x in a)} rank triples vs {sum(x[1] for x in b)} symbolic states; {tb:.6f}s vs {tf:.6f}s, {tb/tf:.1f}x')
    # Actual three-edge smoothing example.
    from local_lift import signport
    from free_bend_order import Edge,route
    p=[(-2,-3,0),(2,-1,2),(0,-2,-3),(2,2,-1),(-3,0,-2),(-1,2,2)]
    E=[Edge(0,1,(1,0,2)),Edge(2,3,(2,1,0)),Edge(4,5,(0,2,1))]
    R=[route(p,e) for e in E]
    s=[z for r in R for z in (signport(*r[0]),signport(*r[-1][::-1]))]
    assert fast(p,s)[0]
    print('Actual known lift passes necessary port compatibility.')
if __name__=='__main__':controls()
