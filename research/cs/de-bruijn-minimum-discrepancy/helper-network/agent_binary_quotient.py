"""Direct exact bit automaton for order-three constant-interior uniform metric.
One mask stores p_i=-1 versus 0. Every transition follows from emission,
then unique first-maximum rotation of the cyclic y sequence.
"""
import json,sys,subprocess,time
from agent_uniform_contact import direct

def step(mask,a,k):
    if a:
        bit=1<<(a-1)
        if mask&bit:return None
        return mask|bit,0
    missing=(~mask)&((1<<(k-1))-1)
    s=(missing&-missing).bit_length() if missing else k
    return mask>>s,s%k

def build(k):
    root=((1<<(k-1))-1,0,0);V=set();A=set()
    for m in range(1<<(k-1)):
        for a in range(k):
            q=step(m,a,k)
            if q is None:continue
            M,s=q
            for b in range(k):
                r=step(M,(b-s)%k,k)
                if r is None:continue
                N,t=r
                for c in range(k):
                    if step(N,(c-s-t)%k,k)is None:continue
                    x=m,a,b;y=M,(b-s)%k,(c-s)%k;label=((b-a)%k)*k+(c-b)%k
                    if not label and x!=root:continue
                    V.update((x,y));A.add((x,y,label,-s%k))
    V={x:i for i,x in enumerate(sorted(V))};rep=sorted(V,key=V.get)
    E=sorted((V[s],V[t],l,w)for s,t,l,w in A)
    return rep,E,V[root],0

def canon_height(H,k):
    v=[3,0]+[1]*(k-2);y=[H[i]-H[(i+1)%k]+v[(i+1)%k]-1 for i in range(k)]
    P=[0]
    for a in y:P.append(P[-1]+a)
    assert P[-1]==1
    s=P[:-1].index(max(P[:-1]));Y=y[s:]+y[:s];p=0;m=0
    for i,a in enumerate(Y[:-1]):
        p+=a;assert p in (0,-1)
        if p==-1:m|=1<<i
    return m,s

def crosscheck(k):
    from agent_uniform_metric_graph import graph
    v=[3,0]+[1]*(k-2);h,V,E,P=graph(v)
    pairs={}
    for H,a,b in V:
        m,s=canon_height(H,k);pairs[H,a,b]=((m,(a-s)%k,(b-s)%k),-s%k)
    old={(pairs[s][0],pairs[t][0],l,(pairs[t][1]-pairs[s][1])%k)for s,t,l in E}
    R,A,root,p=build(k);new={(R[s],R[t],l,w)for s,t,l,w in A}
    assert old==new,(len(old),len(new),len(old-new),len(new-old))
    print('EXACT QUOTIENT GRAPH EQUALITY',k,len(R),len(A),flush=True)

def run(k,cap=15000000):
    t=time.monotonic();R,A,root,p=build(k);print(k,'bit quotient',len(R),len(A),'build sec',round(time.monotonic()-t,3),flush=True)
    inp=f'{k} {len(R)} {len(A)} {root} {p}\n'+''.join(f'{s} {t} {l} {w}\n'for s,t,l,w in A)
    for seed in (0,11,97):
        line,ans=subprocess.check_output(['/tmp/agent_uniform_quotient',str(cap),str(seed)],input=inp,text=True).splitlines();print(k,seed,line,flush=True)
        if line.startswith('FOUND'):
            W=[];phase=p
            for i in map(int,ans.split()):
                s,t,l,w=A[i];W.append((R[s][1]-phase)%k);phase=(phase+w)%k
            assert phase==p
            r=direct(W,k,3);assert 'S'in r
            print('UNIFORM COMPLETE',r['uniform contact'],flush=True)
            json.dump({'k':k,'n':3,'W':W,'d':r['d'],'contacts':r['ct'],'S':r['S']},open(f'agent-binary-quotient-{k}-witness.json','w'));return
        if line.startswith('UNSAT'):return
if __name__=='__main__':
 if sys.argv[1]=='check':
    for k in map(int,sys.argv[2:]):crosscheck(k)
 else:run(int(sys.argv[1]),int(sys.argv[2])if len(sys.argv)>2 else 15000000)
