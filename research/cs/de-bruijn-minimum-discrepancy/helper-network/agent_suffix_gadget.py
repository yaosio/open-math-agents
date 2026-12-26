"""Universal safe contact suffix and exact middle-walk problem for k>=5.
Works in order-three constant-interior binary quotient.
"""
from agent_binary_quotient import build,step
from agent_uniform_contact import direct
from collections import Counter
import json,sys,subprocess,time

def suffix(k):
    assert k>=5
    P=[];a,b=3,k-2
    while a<=b:
        P.append(a);a+=1
        if a<=b:P.append(b);b-=1
    S=[1,k-1]+P+[k-1,k-1,1,2]
    assert len(S)==k+2
    assert Counter(S)=={a:(2 if a==1 else 3 if a==k-1 else 1)for a in range(1,k)}
    # Starting remaining-count deficits. The exact fixed metric box
    # in the pure0 gauge is 0<=q<=3 and -2<=q_a-q_b<=1 for 0<a<b.
    q=[0,2]+[1]*(k-3)+[3]
    def safe():
        return all(0<=x<=3 for x in q)and all(-2<=q[a]-q[b]<=1 for a in range(1,k)for b in range(a+1,k))
    assert safe()
    for a in S:
        q[a]-=1;assert safe()
    assert q==[0]*k
    T=S+[0,0]
    labels=[((T[i+1]-T[i])%k)*k+(T[i+2]-T[i+1])%k for i in range(len(S))]
    assert len(set(labels))==k+2 and 0 not in labels
    return S,labels

def test(k,cap=15000000):
    S,Z=suffix(k);t=time.monotonic();R,A,root,p=build(k);I={x:i for i,x in enumerate(R)}
    # Suffix starts at actual height [0,-2,-1,...,-1,-3].
    # Its token prefix canonicalization rotates by k-1; bit 2 unset.
    target=I[((1<<(k-1))-1)^2,2,0];targetp=1
    # Independently replay the prescribed suffix through the quotient graph.
    adj={}
    for i,(s,t,l,w)in enumerate(A):adj.setdefault((s,l),[]).append((t,w,i))
    v=target;phase=targetp
    for a,l in zip(S,Z):
        assert (R[v][1]-phase)%k==a
        choices=adj[v,l];assert len(choices)==1,(v,l,choices)
        u,w,_=choices[0];phase=(phase+w)%k;v=u
    assert v==root and phase==p
    # Find forced pure0 anchor edge. Reserve suffix labels and label 0.
    anchor=adj[root,0];assert len(anchor)==1
    _,_,edge=anchor[0]
    inp=f'{k} {len(R)} {len(A)} {edge} {p} {target} {targetp} {len(Z)}\n'+''.join(f'{s} {t} {l} {w}\n'for s,t,l,w in A)+' '.join(map(str,Z))+'\n'
    print(k,'suffix',S,'target',R[target],targetp,'graph',len(R),len(A),flush=True)
    for seed in (0,11,97):
        line,ans=subprocess.check_output(['/tmp/agent_suffix_middle',str(cap),str(seed)],input=inp,text=True).splitlines();print(k,seed,line,flush=True)
        if line.startswith('FOUND'):
            W=[];phase=p
            for i in map(int,ans.split()):
                s,t,l,w=A[i];W.append((R[s][1]-phase)%k);phase=(phase+w)%k
            assert phase==targetp
            W+=S
            r=direct(W,k,3);assert 'S'in r
            print('UNIFORM COMPLETE',r['uniform contact'],flush=True)
            json.dump({'k':k,'n':3,'W':W,'d':r['d'],'contacts':r['ct'],'S':r['S']},open(f'agent-suffix-{k}-witness.json','w'));return
        if line.startswith('UNSAT'):break

if __name__=='__main__':
    if sys.argv[1]=='check':
        for k in map(int,sys.argv[2:]):print(k,suffix(k))
    else:test(int(sys.argv[1]),int(sys.argv[2])if len(sys.argv)>2 else 15000000)

# Independent exhaustive one-sided DP for the k=5 negative control.
# Not used in the bidirectional search implementation.
def verify_k5_impossible():
    from functools import lru_cache
    k=5;_,Z=suffix(k);R,A,root,p=build(k);I={x:i for i,x in enumerate(R)}
    target=I[((1<<(k-1))-1)^2,2,0]
    adj=[[] for _ in R]
    for s,t,l,w in A:adj[s].append((t,l,w))
    start=[(t,w) for t,l,w in adj[root] if l==0];assert len(start)==1
    U0=1+sum(1<<l for l in Z);ALL=(1<<(k*k))-1
    @lru_cache(None)
    def possible(v,phase,U):
        if U==ALL:return v==target and phase==1
        return any(possible(t,(phase+w)%k,U|(1<<l)) for t,l,w in adj[v] if not U>>l&1)
    x=start[0];assert not possible(x[0],(p+x[1])%k,U0)
    print('independent exact k=5 negative control',possible.cache_info())
