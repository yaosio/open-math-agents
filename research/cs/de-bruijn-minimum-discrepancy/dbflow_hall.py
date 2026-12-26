"""Exact necessary pruning: each base history has k incoming and k outgoing
labels paired through equal lifted potentials. Retain only pairings in local
perfect matchings; iteratively remove impossible embeddings and anchor-SCC
outsiders. These are necessary conditions for a single Euler cycle."""
import itertools,sys,time,json,numpy as np
from dbbox_general import graph

def support(rows,k):
    full=(1<<k)-1;pre=[{0}]
    for row in rows:
        ns=set()
        for x in pre[-1]:
            choices=row&~x
            while choices:
                b=choices&-choices;choices^=b;ns.add(x|b)
        if not ns:return None
        pre.append(ns)
    if full not in pre[-1]:return None
    good={full};ret=[0]*k
    for i in range(k-1,-1,-1):
        ns=set()
        for x in pre[i]:
            choices=rows[i]&~x
            while choices:
                b=choices&-choices;choices^=b
                if x|b in good:ret[i]|=b;ns.add(x)
        good=ns
    return ret

def prune(V,E,k,n,verbose=False):
    N=len(E);H=k**(n-1);K=k**n
    byh=[[] for _ in range(H)];inc=[[] for _ in V];out=[[] for _ in V];labs=[[] for _ in range(K)]
    for i,v in enumerate(V):byh[v[1]].append(i)
    for z,(a,b,l,_) in enumerate(E):out[a].append(z);inc[b].append(z);labs[l].append(z)
    live=bytearray([1])*N;num=0
    while True:
        num+=1;rem=set()
        if any(not any(live[z]for z in L)for L in labs):return None,'missing-label',num
        for h in range(H):
            rows=[0]*k;data=[]
            for v in byh[h]:
                A=B=0
                for z in inc[v]:
                    if live[z]:A|=1<<(E[z][2]//H)
                for z in out[v]:
                    if live[z]:B|=1<<(E[z][2]%k)
                data.append((v,A,B));x=A
                while x:
                    bit=x&-x;x^=bit;rows[bit.bit_length()-1]|=B
            allowed=support(rows,k)
            if allowed is None:return None,'Hall-obstruction',num
            for v,A,B in data:
                for z in inc[v]:
                    if live[z] and not (allowed[E[z][2]//H]&B):rem.add(z)
                sup=0;x=A
                while x:
                    bit=x&-x;x^=bit;sup|=allowed[bit.bit_length()-1]
                for z in out[v]:
                    if live[z] and not(sup>>(E[z][2]%k)&1):rem.add(z)
        for z in rem:live[z]=0
        def visit(adj,d):
            seen={0};q=[0]
            for v in q:
                for z in adj[v]:
                    if live[z]:
                        u=E[z][d]
                        if u not in seen:seen.add(u);q.append(u)
            return seen
        both=visit(out,1)&visit(inc,0)
        for z,(a,b,l,_) in enumerate(E):
            if live[z] and (a not in both or b not in both):live[z]=0;rem.add(z)
        if verbose:print('round',num,'removed',len(rem),'remains',sum(live),flush=True)
        if not rem:break
    ids={v:i for i,v in enumerate(sorted(both))}
    return ([V[v]for v in sorted(both)],[(ids[a],ids[b],l,z)for i,(a,b,l,z)in enumerate(E)if live[i]]),'ok',num

def classdata(k,n,c):
    m=k-1;T=np.zeros((m,m),dtype=np.int8)
    for j,(a,b)in enumerate(itertools.combinations(range(m),2)):
        t=c>>(2*j)&3;T[a,b]=t;T[b,a]=n-t
    return T
if __name__=='__main__':
    k=int(sys.argv[1]);limit=int(sys.argv[2]);n=3
    R=json.load(open(f'dbflow-box-rank-{k}.json'));st=time.perf_counter()
    for cnt,c,orb in R[:limit]:
        T=classdata(k,n,c);V,E=graph(k,n,T);new,r,it=prune(V,E,k,n)
        print(c,cnt,len(V),len(E),r,len(new[0])if new else 0,len(new[1])if new else 0,it,round(time.perf_counter()-st,3),flush=True)
