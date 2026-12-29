"""Valid-bin closure for an arbitrary induced subcore.
Only vertices with exactly one available degree impose a per-bin demand;
vertices with more spare degrees can spread demands across several bins.
Any saturated-saturated pair farther than 3 rules out every completion.
"""
import json,itertools as it,collections,time,pathlib
def core_data(dropped=()):
    j=json.load(open(pathlib.Path(__file__).resolve().parent.parent/'certificates/source-nearmiss-77.json'))
    C=sorted(set(range(60))-set(dropped));A={v:set() for v in C}
    for a,b in j['edges']:
        if a in A and b in A:A[a].add(b);A[b].add(a)
    S=[v for v in C if len(A[v])==5];P=[v for v in C if len(A[v])<5]
    cap=[5-len(A[v]) for v in P]
    def reach(v):
        seen={v}
        for _ in range(3):seen|=set.union(*(A[x] for x in seen))
        return seen
    sat_bad=[(u,v) for u,v in it.combinations(S,2) if v not in reach(u)]
    if sat_bad:return None,sat_bad
    D=[sum(1<<i for i,s in enumerate(S) if s not in reach(p)) for p in P]
    N=[sum(1<<i for i,s in enumerate(S) if s in A[p]) for p in P]
    return (C,A,S,P,cap,D,N),[]

def enumerate_bins(dropped=()):
    D0,bad=core_data(dropped)
    if D0 is None:return [],bad,0
    C,A,S,P,cap,D,N=D0
    demand=[d if c==1 else 0 for d,c in zip(D,cap)]
    covering=[sum(1<<j for j,m in enumerate(N) if m>>i&1) for i in range(len(S))]
    found=set();seen=set();full=(1<<len(P))-1
    def visit(chosen,need,cov,minimum):
        if chosen in seen:return
        seen.add(chosen)
        missing=need&~cov
        if not missing:found.add(tuple(P[i] for i in range(len(P)) if chosen>>i&1))
        if chosen.bit_count()==5:return
        candidates=full & ~chosen & ~((1<<minimum)-1)
        if missing:
            candidates=min((candidates&covering[i] for i in range(len(S)) if missing>>i&1),key=int.bit_count)
        while candidates:
            bit=candidates&-candidates;candidates-=bit
            i=bit.bit_length()-1
            visit(chosen|bit,need|demand[i],cov|N[i],minimum)
    for i in range(len(P)):
        visit(1<<i,demand[i],N[i],i)
    return sorted(found),[],len(seen)
if __name__=='__main__':
 for v in [(),(0,),(12,),(24,),(36,),(48,),(0,12),(24,25)]:
    t=time.monotonic();good,bad,states=enumerate_bins(v)
    print(v,'valid bins',len(good),collections.Counter(map(len,good)),'saturated bad',bad[:3],'states',states,'s',time.monotonic()-t)
