"""Exact all-repeat-length verification of one k3 suffix pattern.
Does not prove all k3; proves this regular-language family is impossible.
See notes/pumped-suffix-family.md for translation and saturation proof.
"""
from integer_transversal import solve,verify
from functools import lru_cache
from itertools import product
from collections import deque

@lru_cache(None)
def feasible(C):
    return verify(C,solve(C)) and not any((x-u)*(y-v)>0 for i,(x,y) in enumerate(C) for u,v in C[i+1:])

def run(t):
    r=11+t
    A=[(j,j if j<4 else 7 if j==4 else j+5) for j in range(r+1)]
    E=[(14,10),(r+3,r+4),(r+4,r+2),(r+4,r+5)]
    B={j:(j+5,j) for j in list(range(5,9))+list(range(11,r+1))}
    D=[[j for j,a in enumerate(A) if feasible(tuple(sorted([a,e])))] for e in E]
    count=0
    for v in product(*D):
        G={}
        for j,e in zip(v,E):G.setdefault(j,[A[j]]).append(e)
        if not all(feasible(tuple(sorted(q))) for q in G.values()):continue
        count+=1
        M={0}
        for i in range(5,r+1):
            if i not in B:
                M={m>>1 for m in M};continue
            cand=0
            for j in range(max(0,i-5),min(r,i+5)+1):
                if feasible(tuple(sorted(G.get(j,[A[j]])+[B[i]]))):cand|=1<<(j-i+5)
            M={(m|1<<b)>>1 for m in M for b in range(11) if cand>>b&1 and not m>>b&1}
            if not M:break
        if M:return True,count,v
    return False,count,None

def pump_proof():
    T=[[(m|(1<<j))>>1 for j in range(11) if not m>>j&1] for m in range(1024)]
    worst_to=worst_from=0
    for m in range(1024):
        dist={m:0};Q=deque([m])
        while Q:
            a=Q.popleft()
            for b in T[a]:
                assert b.bit_count()>=a.bit_count()
                if b not in dist:dist[b]=dist[a]+1;Q.append(b)
        c=m.bit_count();packed=(1<<c)-1
        assert dist[packed]<=9
        worst_to=max(worst_to,dist[packed])
        if m==packed:
            assert packed in T[packed]
            assert set(dist)=={x for x in range(1024) if x.bit_count()>=c}
            assert max(dist.values())<=10
            worst_from=max(worst_from,max(dist.values()))
    print('transfer saturation',worst_to,worst_from,'sum',worst_to+worst_from,flush=True)

if __name__=='__main__':
    pump_proof()
    for t in range(40):
        a,b,c=run(t);assert not a,(t,b,c);print(t,b,flush=True)
    print('PASS all t>=0 via finite bases and saturated transfer',flush=True)
