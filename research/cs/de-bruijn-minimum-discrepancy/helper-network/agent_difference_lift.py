"""Small order-three difference-lift experiment; no unrestricted search.
Build a balanced integrated difference Euler tour under a fixed cyclic
or noncyclic width-three metric; bounded node cap. Exact certificate checker
checks all translates and contacts, then reconstructs an optimal Euler word.
"""
from collections import defaultdict,Counter
from random import Random
import json,sys,time

def verify(W,k,n,d):
    L=k**(n-1)
    assert len(W)==L and Counter(W)=={a:L//k for a in range(k)}
    D=[(W[(i+1)%L]-W[i])%k for i in range(L)]
    assert len({tuple(D[(i+j)%L]for j in range(n-1))for i in range(L)})==L
    assert W[:n]==[0]*n
    assert all(d[a][a]==0 and all(0<=d[a][b]<=n and d[a][b]+d[b][a]==n for b in range(k) if a!=b) for a in range(k))
    assert all(d[a][c]<=d[a][b]+d[b][c]for a in range(k)for b in range(k)for c in range(k))
    # Upcoming prefix and height, then emit first letter.
    edges=[];owners=defaultdict(set)
    counts=[0]*k
    for t in range(L):
        for j in range(k):
            G=[d[j][a]+counts[(a-j)%k]for a in range(k)]
            assert all(-d[a][b]<=G[a]-G[b]<=n-d[a][b] for a in range(k) for b in range(k))
            G=tuple(g-G[0]for g in G)
            vertex=tuple((W[(t+i)%L]+j)%k for i in range(n-1)),G
            a=(W[t]+j)%k
            H=tuple(g+int(i==a)-int(a==0)for i,g in enumerate(G))
            target=tuple((W[(t+i+1)%L]+j)%k for i in range(n-1)),H
            edges.append((vertex,target,a));owners[vertex].add(j)
        counts[W[t]]+=1
    adj=defaultdict(list)
    for s,t,a in edges:adj[s].append((t,a))
    assert Counter(s for s,t,a in edges)==Counter(t for s,t,a in edges)
    contact=[set()for _ in range(k)]
    for J in owners.values():
        for j in J:contact[j]|=J-{j}
    seen={0}
    while True:
        T=seen|set().union(*(contact[i]for i in seen))
        if T==seen:break
        seen=T
    if len(seen)<k:return False,sorted(map(sorted,contact)),None
    # Independent Euler traversal in augmented graph, emission labels.
    start=edges[0][0];stack=[(start,None)];out=[]
    while stack:
        v,a=stack[-1]
        if adj[v]:
            u,b=adj[v].pop();stack.append((u,b))
        else:
            stack.pop()
            if a is not None:out.append(a)
    S=out[::-1];assert len(S)==k**n
    assert len({tuple(S[(i+j)%len(S)]for j in range(n))for i in range(len(S))})==len(S)
    C=[0]*k;lo=[[0]*k for _ in range(k)];hi=[[0]*k for _ in range(k)]
    for a in S:
        C[a]+=1
        for b in range(k):
            for c in range(k):
                x=C[b]-C[c];lo[b][c]=min(lo[b][c],x);hi[b][c]=max(hi[b][c],x)
    assert max(hi[a][b]-lo[a][b]for a in range(k)for b in range(k))==n
    return True,sorted(map(sorted,contact)),S

def cyclic_box(k):
    # Translation-invariant integer width3 box only for odd k.
    assert k%2
    return [[0 if a==b else (1 if (b-a)%k<=k//2 else 2) for b in range(k)]for a in range(k)]

def search(k,d,cap,seed=11):
    # General metric: all translated prefix tests reduced to one
    # set of pairwise bounds on base prefix counts.
    lo=[[max(-d[(a+j)%k][(b+j)%k]-d[j][(a+j)%k]+d[j][(b+j)%k]for j in range(k))for b in range(k)]for a in range(k)]
    hi=[[min(3-d[(a+j)%k][(b+j)%k]-d[j][(a+j)%k]+d[j][(b+j)%k]for j in range(k))for b in range(k)]for a in range(k)]
    C=[3]+[0]*(k-1);W=[0,0,0];L=k*k
    def safe(a):
        return all(lo[a][b]<=C[a]-C[b]<=hi[a][b] and lo[b][a]<=C[b]-C[a]<=hi[b][a] for b in range(k)if b!=a)
    if not safe(0):return None,0,0
    nodes=complete=0
    R=Random(seed)
    def visit(mask):
        nonlocal nodes,complete
        nodes+=1
        if nodes>=cap:return None
        a,b=W[-2:]
        delta=(b-a)%k
        if len(W)==L:
            e=(-b)%k;mask2=(1<<(delta*k+e))|(1<<(e*k))
            if mask&mask2 or mask2.bit_count()!=2:return None
            complete+=1
            ok,ct,S=verify(W,k,3,d)
            if ok:return W[:],ct,S
            return None
        choices=[]
        for v in range(k):
            if C[v]>=k:continue
            e=(v-b)%k;q=1<<(delta*k+e)
            if mask&q:continue
            C[v]+=1;good=safe(v);C[v]-=1
            if good:choices.append((R.random(),C[v],v,q))
        # Constrained count balance first, then randomized ties.
        for _,__,v,q in sorted(choices,key=lambda x:(x[1],x[0])):
            C[v]+=1;W.append(v)
            x=visit(mask|q)
            if x:return x
            W.pop();C[v]-=1
            if nodes>=cap:return None
        return None
    result=visit(1)
    return result,nodes,complete
if __name__=='__main__':
    cap=int(sys.argv[1]) if len(sys.argv)>1 else 100000
    for k in map(int,sys.argv[2:] or [3,5,7]):
        t=time.monotonic();d=cyclic_box(k)
        result,nodes,C=search(k,d,cap)
        print('k',k,'nodes',nodes,'balanced complete lifts',C,'success',bool(result),'sec',round(time.monotonic()-t,3),flush=True)
        if result:
            W,ct,S=result
            print('W',W,'contacts',ct,flush=True)
            json.dump({'k':k,'n':3,'W':W,'d':d,'contacts':ct,'S':S},open(f'agent-difference-lift-{k}.json','w'),separators=(',',':'))
