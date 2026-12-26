"""Search only the four prescribed ICR orbits of Cameron-Lyons' LTS note.
A small exact MILP gadget search, not exhaustive search on full de Bruijn graph.
"""
from collections import defaultdict
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
import json,sys,time

def F(s):return s[1:]+((s[0]+1)%3,)
def orbit(s):
    q=s;l=[s];s=F(s)
    while q!=s:l.append(s);s=F(s)
    return l

def solve(n,limit=25):
    # At n>=4, four orbit seeds from note.
    seeds=[(0,)*(n-1)+(2,), (0,)*(n-2)+(1,1), (0,)*(n-3)+(1,2,2), (0,)*(n-3)+(2,1,2)]
    def word_from_delta(d):
        s=[0]
        for a in d[1:]:s.append((s[-1]-a)%3)
        assert (s[-1]-s[0]-1)%3==d[0]
        return tuple(s)
    seeds=[word_from_delta(d) for d in seeds]
    Q=[];parts=[]
    for s in seeds:
        o=orbit(s);parts.extend([len(Q)]*len(o));Q+=o
    assert len(Q)==len(set(Q))
    N=len(Q);index={s:i for i,s in enumerate(Q)}
    # Note root orbit seed may not contain pure words? check and print.
    pure=[index.get((a,)*n) for a in range(3)]
    if any(i is None for i in pure):
        print('missing pure',pure,'n',n,flush=True);return
    arcs=[]
    for i,s in enumerate(Q):
        b=s[0]
        for c in range(3):
            t=s[1:]+(c,)
            if t not in index:continue
            j=index[t]
            opts=[(d,d) for d in range(3)] if c==(b+1)%3 else [(c,(b+1)%3)]
            for ds,dt in opts:
                if i in pure and ds==pure.index(i):continue
                if j in pure and dt==pure.index(j):continue
                arcs.append((i,j,ds,dt,c!=(b+1)%3))
    M=len(arcs); nv=M+N
    ri=[];ci=[];vv=[];lo=[];hi=[]
    def row(xs,l,u):
        r=len(lo)
        for i,v in xs:ri.append(r);ci.append(i);vv.append(v)
        lo.append(l);hi.append(u)
    for i in range(N):
        row([(j,1) for j,(s,t,ds,dt,w) in enumerate(arcs) if s==i],1,1)
        row([(j,1) for j,(s,t,ds,dt,w) in enumerate(arcs) if t==i],1,1)
        for d in range(3):
            row([(j,1) for j,(s,t,ds,dt,w) in enumerate(arcs) if s==i and ds==d]+[(j,-1) for j,(s,t,ds,dt,w) in enumerate(arcs) if t==i and dt==d],0,0)
    # root index 0. MTZ only for arcs to nonroot.
    for j,(s,t,ds,dt,w) in enumerate(arcs):
        if t!=0:
            row([(M+t,1),(M+s,-1),(j,-N)],1-N,np.inf)
    cost=[int(a[-1]) for a in arcs]+[0]*N
    lb=[0]*nv;ub=[1]*M+[N-1]*N;ub[M]=0
    st=time.perf_counter()
    r=milp(cost,integrality=[1]*M+[0]*N,bounds=Bounds(lb,ub),constraints=LinearConstraint(coo_matrix((vv,(ri,ci)),shape=(len(lo),nv)).tocsr(),lo,hi),options={'time_limit':limit})
    print('n',n,'states',N,'arcs',M,'status',r.status,'seconds',round(time.perf_counter()-st,3),'objective',r.fun,flush=True)
    if r.x is None:return
    choice={s:(t,ds,dt,w) for j,(s,t,ds,dt,w) in enumerate(arcs) if r.x[j]>.5}
    x=0;seen=set()
    while x not in seen:
        seen.add(x);t,ds,dt,w=choice[x];assert choice[t][1]==dt;x=t
    assert len(seen)==N and x==0
    # labels symbolic orbit seed index and offset.
    labels={s:(g,j) for g,seed in enumerate(seeds) for j,s in enumerate(orbit(seed))}
    switches=[(labels[Q[i]],labels[Q[t]],ds,dt)for i,(t,ds,dt,w) in choice.items() if w]
    ds={(g,j):choice[i][1]for i,s in enumerate(Q) for g,j in [labels[s]]}
    print('switches',switches,flush=True)
    json.dump({'n':n,'switches':switches,'depths':[[g,j,v]for (g,j),v in ds.items()]},open(f'ternary_superroot_{n}.json','w'))

if __name__=='__main__':
    for n in map(int,sys.argv[1:] or ['4','5','6']):solve(n)
