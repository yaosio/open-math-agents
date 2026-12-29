"""Exact layer-imbalance pruning on odd unicyclic cubic prism fragments."""
from pentagon_diag import canonical,get_edges
import json,time

def odd_cycle_differences(c):
    # Long fragment: q0..q4 cycle, attached leaves a0..a4. c[v] is
    # red exterior degree in layer 1 minus layer 0.
    leaf=c[5:];b=[c[i]-leaf[i] for i in range(5)]
    # y_i belongs to edge q_i q_(i+1). y_(i-1)+y_i=b_i.
    twice=[sum((-1)**j*b[(i-j)%5] for j in range(5)) for i in range(5)]
    if any(x not in (-2,0,2) for x in twice) or any(abs(x)>1 for x in leaf):return None
    return [x//2 for x in twice]+leaf

def state_differences(mask):
    # short/long share 10 base ports: two on each of five outside leaves.
    return [0]*5+[sum((mask>>(14+10+2*i+j))&1 for j in range(2))-sum((mask>>(14+2*i+j))&1 for j in range(2)) for i in range(5)]
if __name__=='__main__':
 s=canonical();cert=json.load(open('prism-hamilton/notes/pentagon-direct.json')); impossible={r['short'] for r in cert['fail'] if not r['available']}; t=time.monotonic()
 excluded={m for m in s.values() if odd_cycle_differences(state_differences(m)) is None};print('total',len(s),'impossible',len(impossible),'excluded balance',len(excluded),'all excluded indeed impossible',excluded<=impossible,'sec',time.monotonic()-t)
 print('forced edge diff histogram',__import__('collections').Counter(sum(x!=0 for x in odd_cycle_differences(state_differences(m))) for m in s.values() if m not in excluded))

# Entire path-cover generation using forced differences, and branching only on equal-layer edges.
def covers(mask):
    from pentagon_diag import signature
    E,k=get_edges(True); y=odd_cycle_differences(state_differences(mask));
    if y is None:return {},0
    p=mask>>14; base=[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]
    # The long edge ordering is 10 upper horizontal, 10 lower horizontal, 10 rungs, 20 stubs.
    d0=[0]*10
    for j in range(10):d0[5+j//2]+=(p>>j)&1
    assigned=0;free=[]
    for i,(u,v) in enumerate(base):
        if y[i]==1:assigned|=1<<i;d0[u]+=1;d0[v]+=1
        elif y[i]==-1:assigned|=1<<(10+i)
        else:free.append((i,u,v))
    # each vertex must eventually have horizontal+stub red degree 1 or 2 (rung fills deficit)
    remaining=[0]*10
    for _,u,v in free:remaining[u]+=1;remaining[v]+=1
    out={};nodes=0
    def visit(j,b):
        nonlocal nodes;nodes+=1
        if any(d0[v]>2 or d0[v]+remaining[v]<1 for v in range(10)):return
        if j==len(free):
            for v in range(10):
                if d0[v]==1:b|=1<<(20+v)
            b|=p<<30;s=signature(E,k,b)
            if s:out.setdefault(s,b)
            return
        i,u,v=free[j];remaining[u]-=1;remaining[v]-=1
        visit(j+1,b)
        d0[u]+=1;d0[v]+=1;visit(j+1,b|(1<<i)|(1<<(10+i)));d0[u]-=1;d0[v]-=1
        remaining[u]+=1;remaining[v]+=1
    visit(0,assigned);return out,nodes

if __name__=='__main__':
    from pentagon_diag import longsearch
    st=time.monotonic();N=0;bad=0;good=0;none=0
    for s,m in canonical().items():
        out,n=covers(m);N+=n;good+=s in out;none+=not out
    print('new all-signature test',good,'direct',none,'no coloring',N,'nodes',time.monotonic()-st,'sec')
    st=time.monotonic();N0=0;compare=0
    for s,m in canonical().items():
        out,n=longsearch(m>>14);N0+=n;out2,_=covers(m)
        if set(out)!=set(out2):compare+=1
    print('comparison mismatches',compare,'original full-cover nodes',N0,'comparison sec',time.monotonic()-st)
