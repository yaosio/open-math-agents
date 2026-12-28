"""Exact determinant-sign graph construction, quotient and SAT experiments."""
import itertools as I,json,sys,time,random,collections
from pysat.solvers import Solver

def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def signed_graph(z):
    n=len(z); P=list(I.combinations(range(n),2)); ids={p:i for i,p in enumerate(P)}; masks=[]; zero=[]
    for i,j in P:
        v=cross(z[i],z[j]); m=0; zz=(1<<i)|(1<<j)
        for l in range(n):
            if l not in (i,j):
                q=dot(z[l],v); assert q; m|=(q>0)<<l
        masks.append(m);zero.append(zz)
    E=[]
    for p,(i,j) in enumerate(P):
        for k in (i,j):
            for l in range(n):
                if l==i or l==j:continue
                q=ids[tuple(sorted((k,l)))]
                if q<=p:continue
                active=((1<<n)-1)^(zero[p]|zero[q]); d=(masks[p]^masks[q])&active
                if d==0:E.append((p,q,0))
                if d==active:E.append((p,q,1))
    assert len(E)==2*len(P)
    return P,E

def sat(P,E,mode='full',solver='cadical195',budget=None):
    t=time.perf_counter(); n=len(P);N=2*n if mode in ('full','different') else n; clauses=[]
    def v(i,c):return 3*i+c+1
    for i in range(N):
        clauses.append([v(i,c) for c in range(3)])
        clauses.extend([-v(i,c),-v(i,d)] for c,d in I.combinations(range(3),2))
    for p,q,s in E:
        if mode in ('full','different'):
            for i in (0,1):
                for c in range(3):clauses.append([-v(2*p+i,c),-v(2*q+(i^s),c)])
        else:
            perm=(0,2,1) if mode=='swap' and s else (0,1,2)
            for c in range(3):clauses.append([-v(p,c),-v(q,perm[c])])
    if mode=='different':
        for i in range(n):
            for c in range(3):clauses.append([-v(2*i,c),-v(2*i+1,c)])
    # Global cyclic colour renaming is only sound in unrestricted/identical cases.
    if mode!='swap':clauses.append([v(0,0)])
    with Solver(name=solver,bootstrap_with=clauses) as slv:
        if budget is not None:slv.conf_budget(budget);r=slv.solve_limited()
        else:r=slv.solve()
        model=set(slv.get_model()) if r else None;stats=slv.accum_stats()
    if model:
        c=[next(c for c in range(3) if v(i,c) in model) for i in range(N)]
        if mode in ('full','different'):full=c
        elif mode=='same':full=[x for c0 in c for x in (c0,c0)]
        else:full=[x for c0 in c for x in (c0,(0,2,1)[c0])]
        assert all(full[2*p+i]!=full[2*q+(i^s)] for p,q,s in E for i in [0,1])
    else:full=None
    return {'mode':mode,'answer':r,'vars':3*N,'clauses':len(clauses),'seconds':time.perf_counter()-t,'stats':stats,'coloring':full}
if __name__=='__main__':
    z=json.load(open(sys.argv[1]))['integer_normals'];P,E=signed_graph(z);print('graph',len(P),len(E),'twisted',sum(s for _,_,s in E),flush=True)
    for mode in ['swap','full','same']:
        r=sat(P,E,mode,budget=500000); print({k:v for k,v in r.items() if k!='coloring'},flush=True)
        if r['answer']: print('coloring',r['coloring'],flush=True)
