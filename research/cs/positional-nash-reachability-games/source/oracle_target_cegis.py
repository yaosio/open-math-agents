#!/usr/bin/env python3
"""Targeted SAT/CEGIS search for a genuine graph counterexample with vertex targets.
Only a fixed owner partition and target map; no unrestricted claims.
"""
import sys, time, random, json, threading, subprocess, itertools, re
from pysat.solvers import Solver
from pysat.formula import IDPool
n=int(sys.argv[1]) if len(sys.argv)>1 else 9
budget=float(sys.argv[2]) if len(sys.argv)>2 else 90
own=[0,1,2,3,4,0]+[i%5 for i in range(1,n-5)]
target=[1,4,5,2,3] # only to determine player count in this unknown-target variant
k=len(target);N=1<<n
assert len(own)==n and all(own[v]!=i for i,v in enumerate(target))
B=[sum(1<<v for v in range(n) if own[v]==i) for i in range(k)]
pool=IDPool(); S=Solver(name='glucose4'); start=time.monotonic()
def var(*a):return pool.id(a)
def clause(*a):S.add_clause(list(a))
def onehot(v):
    S.add_clause(v)
    for i,a in enumerate(v):
        for b in v[i+1:]:clause(-a,-b)
dest={v:[w for w in range(1,n) if w!=v] for v in range(n)}
for v in range(n):
    for b in range(2):onehot([var('a',v,b,w) for w in dest[v]])
    for w in dest[v]:
        for z in dest[v]:
            if w>=z:clause(-var('a',v,0,w),-var('a',v,1,z))
# All branching vertices must be reachable; a minimal counterexample has no edge
# to a strict dominator. A claimed reachability witness must have support at an
# earlier time, so disconnected cycles cannot fake reachability.
for avoid in [-1]+list(range(1,n)):
    for u in range(n):clause(var('reach',avoid,0,u) if u==0 else -var('reach',avoid,0,u))
    for t in range(1,n):
        for u in range(n):
            z=var('reach',avoid,t,u)
            if u==avoid:clause(-z);continue
            ls=[var('reach',avoid,t-1,u)]
            for x in range(n):
                if x==avoid or u not in dest[x]:continue
                for b in range(2):
                    e=var('rw',avoid,t,x,b,u);ls.append(e)
                    clause(-e,var('reach',avoid,t-1,x));clause(-e,var('a',x,b,u))
            S.add_clause([-z]+ls)
    if avoid==-1:
        for u in range(n):clause(var('reach',avoid,n-1,u))
    else:
        for u in range(n):
            if avoid in dest[u]:
                for b in range(2):clause(-var('a',u,b,avoid),var('reach',avoid,n-1,u))
encoded=set();badset=set()
def enc(p):
    if p in encoded:return
    encoded.add(p)
    # unique position at each time. Root at t=0; no path can revisit root.
    clause(var('pos',p,0,0))
    for v in range(1,n):clause(-var('pos',p,0,v))
    for t in range(1,n):
        clause(-var('pos',p,t,0))
        onehot([var('pos',p,t,v) for v in range(1,n)])
        for v in range(n):
            b=p>>v&1
            for w in dest[v]:clause(-var('pos',p,t-1,v),-var('a',v,b,w),var('pos',p,t,w))
    for v in range(n):
        hit=var('vis',p,v);ls=[var('pos',p,t,v) for t in range(n)]
        for q in ls:clause(-q,hit)
        S.add_clause([-hit]+ls)
    for i in range(k):
        hs=[]
        for v in range(n):
            if own[v]==i:continue
            b=p>>v&1;t=var('target',i,v,b);vis=var('vis',p,v);h=var('hit',p,i,v);hs.append(h)
            clause(-h,t);clause(-h,vis);clause(-t,-vis,h)
        w=var('win',p,i)
        for h in hs:clause(-h,w)
        S.add_clause([-w]+hs)
    # Restrict to core-like outcomes: never more than k-2 winners (positive-only scoped search).
    from itertools import combinations
    for ii in combinations(range(k),k-1):S.add_clause([-var('win',p,i) for i in ii])
def no_ne(p):
    if p in badset:return
    badset.add(p);enc(p);some=[]
    for i,mask in enumerate(B):
        deviates=[];q=mask
        while q:
            enc(p^q);deviates.append(var('win',p^q,i));q=(q-1)&mask
        d=var('dev',p,i);some.append(d)
        clause(-d,-var('win',p,i));S.add_clause([-d]+deviates)
    S.add_clause(some)
def check(A,Ts):
    W=[]
    for p in range(N):
        seen=set();v=0;es=0
        while v not in seen:
            seen.add(v);b=p>>v&1;es|=1<<(2*v+b);v=A[v][b]
        W.append(sum(1<<i for i,t in enumerate(Ts) if t&es))
    bad=[]
    for p in range(N):
        found=False
        for i,mask in enumerate(B):
            if W[p]>>i&1:continue
            q=mask
            while q:
                if W[p^q]>>i&1:found=True;break
                q=(q-1)&mask
            if found:break
        if not found:bad.append(p)
    return bad
for i in range(k):S.add_clause([var('target',i,v,b) for v in range(n) if own[v]!=i for b in range(2)])
oracle_calls=0;oracle_blocks=0;oracle_classes=0

def oracle(A):
    global oracle_calls
    oracle_calls+=1
    data=str(k)+'\n'+' '.join(map(str,B))+'\n'+'\n'.join(' '.join(map(str,row)) for row in A)+'\n'
    out=subprocess.run(['/tmp/nash-owner-oracle',str(n)],input=data,text=True,capture_output=True,timeout=5)
    assert out.returncode==0,(out.returncode,out.stderr)
    if 'SAT n=' in out.stderr:
        Ts=list(map(int,out.stderr.split('targets ')[-1].split()))
        bad=check(A,Ts)
        assert not bad,('bad oracle witness',A,Ts,bad)
        print('VERIFIED SAT via oracle',A,Ts,flush=True);json.dump({'n':n,'owner':own,'adjacency':A,'target_masks':Ts},open('/tmp/nash-real-counterexample.json','w'));sys.exit(0)
    assert 'sat=0' in out.stdout, out.stdout

def completions(A,free):
    base=[list(row) for row in A];choices=[dest[v] for v,b in free]
    for val in itertools.product(*choices):
        a=[row[:] for row in base]
        for (v,b),w in zip(free,val):a[v][b]=w
        if all(x<y for x,y in a):yield a

def block(A,room):
    global oracle_blocks,oracle_classes
    oracle(A);free=[];slots=[(v,b) for v in range(n) for b in range(2)];rng.shuffle(slots)
    # Exact small-neighborhood generalization: every possible completion of the
    # freed slots must be excluded by the oracle. Cap this extra work tightly.
    if room>10:
        for v,b in slots[:6]:
            trial=free+[(v,b)]; cs=list(completions(A,trial))
            if len(cs)>64:continue
            if time.monotonic()-start>budget-5:break
            for a in cs:
                if a!=A:oracle(a)
            free=trial
            if len(free)>=3:break
    S.add_clause([-var('a',v,b,A[v][b]) for v in range(n) for b in range(2) if (v,b) not in free]);oracle_blocks+=1;oracle_classes+=sum(1 for _ in completions(A,free))
rng=random.Random(20261228);best=N
for p in [0,N-1]+rng.sample(range(N),min(N,12)):no_ne(p)
print('n',n,'owners',own,'unknown edge targets; max winners',k-2,'budget',budget,flush=True)
it=0
while time.monotonic()-start<budget:
    rem=max(0.1,budget-(time.monotonic()-start));tm=threading.Timer(rem,S.interrupt);tm.start()
    ans=S.solve_limited(expect_interrupt=True);tm.cancel();S.clear_interrupt()
    if ans is False:print('UNSAT scope',len(badset),'constraints',len(encoded),'profiles',flush=True);break
    if ans is None:print('TIMEOUT',flush=True);break
    model=set(x for x in S.get_model() if x>0)
    A=[[next(w for w in dest[v] if var('a',v,b,w) in model) for b in range(2)] for v in range(n)]
    Ts=[sum(1<<(2*v+b) for v in range(n) if own[v]!=i for b in range(2) if var('target',i,v,b) in model) for i in range(k)];bad=check(A,Ts);it+=1
    if len(bad)<best:
        best=len(bad);print('best equilibria',best,'round',it,'encoded',len(encoded),'constraints',len(badset),'elapsed',round(time.monotonic()-start,2),flush=True)
        json.dump({'n':n,'owner':own,'target_masks':Ts,'adjacency':A,'equilibria':bad},open('/tmp/nash-oracle-best.json','w'))
    if not bad:print('VERIFIED SAT',A,Ts,flush=True);break
    assert not set(bad)&badset
    block(A,budget-(time.monotonic()-start))
    if it%5==0:print('oracle blocks',oracle_blocks,'completions',oracle_classes,'checks',oracle_calls,flush=True)
    rng.shuffle(bad)
    for p in bad[:min(24,len(bad))]:no_ne(p)
else:print('TIMEOUT between rounds',flush=True)
print('final rounds',it,'best',best,'vars',pool.top,'encoded',len(encoded),'constraints',len(badset),'oracle',oracle_blocks,oracle_classes,oracle_calls,flush=True)
S.delete()
