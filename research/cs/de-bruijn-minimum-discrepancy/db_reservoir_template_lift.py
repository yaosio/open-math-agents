"""Lift successful small core ORBIT TYPES to a larger order by extending
the longest zero run in each cyclic difference pattern. No claim that
the old transitions lift; solve a new core and independently verify."""
import sys,json,itertools,time
from db_reservoir_domains import domains
def template(W,O,core,k):
    cs=[]
    for o in core:
        w=list(map(int,W[min(O[o])]))
        d=[(w[-1]-w[0]-1)%k]+[(a-b)%k for a,b in zip(w,w[1:])]
        cs.append(min(tuple(d[i:]+d[:i])for i in range(len(d))))
    return cs
def lift(n,k,r,lo,source,oldn):
    oldW,oldB,oldO,oo,oldD,*_=domains(oldn,k,r,lo)
    P=template(oldW,oldO,source['core_orbits'],k)
    W,B,O,oid,D,*_=domains(n,k,r,lo)
    core=set()
    for p in P:
        q=[0]*(n-oldn)+list(p);w=[0]
        for a in q[1:]:w.append((w[-1]-a)%k)
        assert (w[-1]-w[0]-1)%k==q[0]
        v=sum(a*k**(n-i-1)for i,a in enumerate(w));core.add(oid[v])
    core|={i for i,d in enumerate(D)if not d}
    print('lifted templates',len(P),'->',len(core),'of',len(O),'core ids',sorted(core),flush=True)
    # Identify orbit types not present in the largest constant-buffer
    # connectivity component. Include them in the variable core.
    B=[tuple(map(int,b))for b in B];ix={z:i for i,z in enumerate(B)};D=[set(x)for x in D];m=k**(n-1)
    shift={}
    for i,z in enumerate(B):
        for a in range(k):
            for b in range(k):
                t=list(z);t[a]+=1;t[b]-=1
                if t[b]>=0:shift[i,a,b]=ix[tuple(t)]
    S={(o,d):i for i,(o,d)in enumerate((o,d)for o in range(len(O))for d in D[o])};par=list(range(len(S)))
    def root(i):
        while par[i]!=i:par[i]=par[par[i]];i=par[i]
        return i
    for (o,d),i in S.items():
        for s in O[o]:
            a=(s//m+1)%k
            for b in range(k):
                if a==b:continue
                t=((b-1)%k)*m+s%m;j=oid[t];z=shift.get((d,a,b))
                if j!=o and z in D[j]:par[root(i)]=root(S[j,z])
    comps={}
    for (o,d),i in S.items():comps.setdefault(root(i),set()).add(o)
    biggest=max(comps.values(),key=len);small=set(range(len(O)))-biggest
    core|=small
    print('outside largest paired-state component',sorted(small),'core after',len(core),sorted(core),flush=True)
    json.dump({'templates':[list(x)for x in P],'core':sorted(core),'small':sorted(small)},open(f'dbreservoir-lift-{n}-{k}.json','w'))
    return sorted(core)
if __name__=='__main__':
    n,k,r,oldn=map(int,sys.argv[1:5]);lo=list(map(int,sys.argv[5].split(',')))
    source=json.load(open(sys.argv[6]));source=source.get('core',source)
    core=lift(n,k,r,lo,source,oldn)
    from db_reservoir_reusecore import solve
    solve(n,k,r,lo,core,60000)
