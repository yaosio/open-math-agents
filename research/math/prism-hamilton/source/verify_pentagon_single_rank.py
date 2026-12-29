"""Independently expand every small rank certificate into the original graph
using exact pentagon path-cover table, and check actual two spanning cycles."""
import json,time,sys
from itertools import combinations
from collections import Counter
from local_replacement import sig
from pentagon_smoothing_core import smooth
from mixed_core import graph,reconstruct

def verify(G,M,rung=None):
    n=1+max(max(e) for e in G);A=[[set() for _ in range(2*n)] for c in (0,1)]
    def edge(u,v,c):assert v not in A[c][u];A[c][u].add(v);A[c][v].add(u)
    for i,(u,v) in enumerate(G):
        for z in (0,1):edge(u+n*z,v+n*z,M[i]>>z&1)
    for u in range(n):
        c=int(len(A[1][u])==1);assert len(A[c][u])==len(A[c][u+n])==1
        if rung is not None and u in rung:assert c==rung[u]
        edge(u,u+n,c)
    for a in A:
        assert all(len(t)==2 for t in a)
        Q=[0];S={0}
        for u in Q:
            for v in a[u]:
                if v not in S:S.add(v);Q.append(v)
        assert len(Q)==2*n

def lift(row,table):
    G=row['G'];Q=row['Q'];j=row['j'];C,W=row['witness'];C=tuple(C);W=(tuple((u,v,tuple(p)) for u,v,p in W[0]),tuple(W[1]),tuple(W[2]));H,x,a,b=smooth(G,Q,j)
    n,adj=graph(G);Q=Q[j:]+Q[:j];S=set(Q);P=[next(v for v,_ in adj[u] if v not in S) for u in Q];R=sorted(set(range(n))-S);mp={v:i for i,v in enumerate(R)}
    hcolor=reconstruct(H,(C,),W);verify(H,hcolor);hindex={tuple(sorted(e)):i for i,e in enumerate(H)}
    k=hcolor[hindex[tuple(sorted((a,b)))]];assert k in (1,2) and x not in C
    p=[hcolor[hindex[tuple(sorted((x,mp[v])))]] for v in P[2:]];assert all(c in (0,3) for c in p) and len(set(p))==2
    color=int(p.count(3)==1);minor=next(i+2 for i,v in enumerate(p) if v==3*color);others=[i for i in (2,3,4) if i!=minor]
    sigs=[[],[]];sigs[color].append((minor,minor+5));sigs[1-color]+=[tuple(others),tuple(v+5 for v in others)]
    for z in (0,1):sigs[k>>z&1].append((z*5,z*5+1))
    state=tuple(tuple(sorted(v)) for v in sigs[::-1]);L=table[state]
    assert len(L)==25
    # Internal long cycle first 10 horizontal copies, then 5 rungs and 10 stubs.
    gc={tuple(sorted((Q[i],Q[(i+1)%5]))):L[i]+2*L[i+5] for i in range(5)}
    for i,(u,v) in enumerate(zip(Q,P)):
        h=L[15+i]+2*L[20+i];assert h==(k if i<2 else p[i-2]);gc[tuple(sorted((u,v)))]=h
    for u,v in G:
        if u not in S and v not in S:gc[tuple(sorted((u,v)))]=hcolor[hindex[tuple(sorted((mp[u],mp[v])))]]
    M=[gc[tuple(sorted(e))] for e in G];verify(G,M,{Q[i]:L[10+i] for i in range(5)})
    return n
if __name__=='__main__':
    t=time.monotonic();T,_=sig([(i,(i+1)%5) for i in range(5)],list(range(5)),5);S=Counter()
    for row in json.load(open(sys.argv[1] if len(sys.argv)>1 else 'prism-hamilton/notes/pentagon-single-rank.json')):S[lift(row,T)]+=1
    print('independent lifted prism verification',S,'total',sum(S.values()),'seconds',time.monotonic()-t)
