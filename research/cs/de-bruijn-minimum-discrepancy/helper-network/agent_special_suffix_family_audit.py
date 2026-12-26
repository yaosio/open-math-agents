"""Independent verification of flexible suffix witnesses and small synthetic DFS controls."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
from random import Random
from pathlib import Path
import json,subprocess,tempfile
from agent_binary_quotient import canon_height,step
from agent_uniform_metric_graph import metric
from agent_difference_lift import verify

def labels(W,k):
    return [((W[(i+1)%len(W)]-W[i])%k)*k+(W[(i+2)%len(W)]-W[(i+1)%len(W)])%k for i in range(len(W))]

def witness(k):
    fn=f'suffix-family-{k}-witness.json' if k<11 else 'suffix-family-b3-11-witness.json'
    q=json.load(open(fn));W,U,d,S=(q[x]for x in ('W','suffix','d','S'));n=q['n'];b=U[-1]
    assert q['k']==k and n==3 and W[-len(U):]==U and W[:3]==[0]*3
    assert len(W)==k*k and Counter(W)=={a:k for a in range(k)}
    assert U[:2]==[b-1,k-1] and U[-4:]==[k-1,k-1,b-1,b]
    assert sorted(U[2:-4])==[a for a in range(1,k-1)if a not in (b-1,b)]
    L=len(W)-len(U);Z=labels(W,k);assert len(set(Z))==k*k
    assert Z[0]==0 and len(U)==k+2 and set(Z[:L]).isdisjoint(Z[L:])
    assert sum(l//k for l in Z[L:])%k==-(b-1)%k
    assert sum(l//k for l in Z[:L])%k==b-1
    H=(0,)*k;states=[]
    for i,a in enumerate(W):
        assert all(-3<=h<=0 for h in H) and all(-1<=H[x]-H[y]<=2 for x in range(1,k)for y in range(x+1,k))
        m,s=canon_height(H,k);v=(m,(a-s)%k,(W[(i+1)%len(W)]-s)%k);phase=-s%k
        states.append((v,phase,H))
        z=step(m,v[1],k);assert z is not None
        H=tuple(h+(a==j)-(a==0)for j,h in enumerate(H))
        assert canon_height(H,k)==(z[0],(s+z[1])%k)
    assert H==(0,)*k
    target=((1<<(k-1))-1)^(1<<(b-1)),b,0
    v,p,Ht=states[L];assert v==target and p==1
    assert states[0][:2]==(((1<<(k-1))-1,0,0),0)
    Hlast=states[-1][2];assert tuple(Hlast[a]-Ht[(a-1)%k]for a in range(k))==(3,0)+(1,)*(k-2)
    # Independently verify stored full Euler word, exactly all triples
    # and all pairwise prefix-difference ranges for every cyclic interval.
    assert len(S)==k**3 and len({tuple(S[(i+j)%len(S)]for j in range(3))for i in range(len(S))})==len(S)
    P=[[0]*k]
    for a in S:
        x=P[-1][:];x[a]+=1;P.append(x)
    assert len(set(P[-1]))==1
    spread=max(max(x[a]-x[b]for x in P)-min(x[a]-x[b]for x in P)for a in range(k)for b in range(k))
    assert spread==3
    assert verify(W,k,n,d)[0]
    assert verify(W,k,n,metric([3,0]+[1]*(k-2)))[0]
    return {'k':k,'b':b,'target':target,'phase':p,'prefix_length':L,'suffix_len':len(U),'verified_euler_length':len(S),'discrepancy':spread}

def compare(exe,k,n,E,anchor,target,C):
    zcount=len(C[0])
    assert all(len(z)==zcount and len(set(z))==zcount and 0 not in z for z in C)
    adj=[[]for _ in range(n)]
    for i,(s,t,l,v)in enumerate(E):adj[s].append(i)
    ALL=(1<<(k*k))-1
    def ref(z):
        start=1|sum(1<<l for l in z)
        @lru_cache(None)
        def visit(f,used):
            if used==ALL:return f==target
            return any(not (used>>E[i][2]&1)and visit(E[i][1],used|1<<E[i][2])for i in adj[f])
        return visit(E[anchor][1],start)
    expected=any(ref(z)for z in C)
    inp=f'{k} {n} {len(E)} {anchor} {target} {len(C)} {zcount}\n'+''.join(' '.join(map(str,e))+'\n'for e in E)+''.join(' '.join(map(str,z))+'\n'for z in C)
    out=subprocess.check_output([str(exe),'1000000','0'],input=inp,text=True)
    line,ans=out.splitlines();got=line.startswith('FOUND')
    assert not line.startswith('CAPPED')
    assert got==expected,(k,n,E,C,expected,line)
    if got:
        c=int(line.split()[-1]);I=list(map(int,ans.split()));assert I[0]==anchor and 0<=c<len(C)
        f=E[anchor][0];used=set()
        for i in I:
            s,t,l,v=E[i];assert f==s and l not in used
            f=t;used.add(l)
        assert f==target and used==set(range(k*k))-set(C[c])
    return expected

def synthetic():
    R=Random(269)
    with tempfile.TemporaryDirectory()as tmp:
        exe=Path(tmp)/'suffix_audit'
        subprocess.run(['g++','-O2','-std=c++17','suffix_family_search.cpp','-o',str(exe)],check=True)
        outcomes=Counter()
        for k in (2,3,4):
            for trial in range(36):
                maxlab=k*k;n=R.randrange(2,6);target=R.randrange(n);E=[(0,R.randrange(n),0,R.randrange(k))]
                # Tiny sparse random graphs, 1–2 possibilities per label.
                for l in range(1,maxlab):
                    for _ in range(R.randrange(1,3)):E.append((R.randrange(n),R.randrange(n),l,R.randrange(k)))
                z=R.randrange(1,max(2,maxlab-1))
                C=list({tuple(sorted(R.sample(range(1,maxlab),z)))for _ in range(8)})
                outcomes[(k,compare(exe,k,n,E,0,target,C))]+=1
        # Force the sole feasible candidate into third uint64 block.
        k=4;desired=(12,13,14,15);C=[z for z in combinations(range(1,k*k),4)if z!=desired][:130]+[desired]
        E=[(l,l+1,l,l%k)for l in range(12)]
        assert compare(exe,k,13,E,0,12,C)
        # Remove unique survivor; now impossible.
        assert not compare(exe,k,13,E,0,12,C[:-1])
        print('synthetic reference comparisons',dict(outcomes),'131-candidate cross-word success and 130-candidate negative passed')
if __name__=='__main__':
    for k in range(6,12):print('witness',witness(k),flush=True)
    synthetic()
