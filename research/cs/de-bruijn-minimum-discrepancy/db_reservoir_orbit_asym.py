"""Measure prospective attachment reachability of constant-buffer ICR
orbits for symmetric interval constraints. This is a necessary/heuristic
condensation test; no full de Bruijn claim without a valid pure core."""
import sys,time,random,heapq,itertools,collections,numpy as np
from db_reservoir_domains_asym import domains
def solve(n,k,r,lo):
    W,B,O,oid,D,I,IH,IB,lower=domains(n,k,r,lo);m=k**(n-1);L=k**n;F=lambda s:s%m*k+(s//m+1)%k
    B=[tuple(map(int,z))for z in B];ix={z:i for i,z in enumerate(B)};D=[set(a)for a in D]
    u=ix.get((r//k,)*k);shift={}
    for i,z in enumerate(B):
        for a in range(k):
            for c in range(k):
                t=list(z);t[a]+=1;t[c]-=1
                if t[c]>=0:shift[i,a,c]=ix[tuple(t)]
    # Component graph on (orbit,buffer), ignoring requirement that an orbit
    # can only be chosen once. Edges reversible. Compute largest component.
    IDs={(o,d):j for j,(o,d)in enumerate((o,d)for o in range(len(O))for d in D[o])}
    P=list(range(len(IDs)))
    def root(x):
        while P[x]!=x:P[x]=P[P[x]];x=P[x]
        return x
    def join(x,y):
        x=root(x);y=root(y);P[x]=y
    for o,d in IDs:
        for s in O[o]:
            a=(s//m+1)%k
            for b in range(k):
                if a==b:continue
                v=((b-1)%k)*m+s%m;j=oid[v]
                if j==o:continue
                z=shift.get((d,a,b))
                if z in D[j]:join(IDs[o,d],IDs[j,z])
    C=collections.defaultdict(set)
    for (o,d),i in IDs.items():C[root(i)].add(o)
    best=max(C.values(),key=len);print('orbit reach',n,k,lo,'buffer states',len(IDs),'components',len(C),'largest',len(best),'of',len(O),'bad',sum(not x for x in D),flush=True)
    if u is None:return
    seeds=[o for o in best if u in D[o]]
    rng=random.Random(23);bestg=0;t=time.perf_counter()
    for tr in range(25):
        o=rng.choice(seeds);grown={o};used=set();d={o:u};heap=[]
        def push(o):
            for s in O[o]:
                if s in used:continue
                a=(s//m+1)%k
                for b in range(k):
                    if a==b:continue
                    v=((b-1)%k)*m+s%m;j=oid[v]
                    if j in grown:continue
                    z=shift.get((d[o],a,b))
                    if z in D[j]:heapq.heappush(heap,(len(D[j]),rng.random(),o,s,j,v,z))
        push(o)
        while heap:
            _,_,o,s,j,v,z=heapq.heappop(heap)
            if j in grown or s in used:continue
            grown.add(j);used.add(s);used.add(v);d[j]=z;push(j)
        if len(grown)>bestg:bestg=len(grown);print('greedy',tr,bestg,'of',len(O),'sec',round(time.perf_counter()-t,3),flush=True)
        if bestg==len(best):break
if __name__=='__main__':
    n,k,r=map(int,sys.argv[1:4]);lo=list(map(int,sys.argv[4].split(',')));solve(n,k,r,lo)
