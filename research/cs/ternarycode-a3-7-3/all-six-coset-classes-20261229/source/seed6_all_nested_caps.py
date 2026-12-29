"""Exact class204 six-slice 34 search via a mandatory 12-word nested slice.
Any 34-code split into three 5D pools each capped12 contains a 12-code.
Normalize that label to zero and its 12-code under residual kernel translations.
"""
from itertools import product,combinations
import json,time,sys
from coset_five_normalization import P,base
J=json.load(open('/tmp/a373-coset-five-normalization.json'));T=None;H=list(zip(*[tuple(map(int,w)) for w in ['1010212','0110001','0001110']]))
F5=list(product(range(3),repeat=5));hd=lambda a,b:sum(x!=y for x,y in zip(a,b))
def syn(w,H):return tuple(sum(a*b[j] for a,b in zip(w,H))%3 for j in range(3))
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def graph(V,dist):
 return [sum(1<<j for j,y in enumerate(V) if i!=j and dist(x,y)) for i,x in enumerate(V)]
def enumclique(G,k):
 nodes=0;out=[]
 def dfs(P,Q):
  nonlocal nodes;nodes+=1
  if len(Q)==k:out.append(tuple(Q));return
  if len(Q)+P.bit_count()<k:return
  vals=[];col=[];q=P;c=0
  while q:
   c+=1;z=q
   while z:
    b=z&-z;i=b.bit_length()-1;z^=b;q^=b;z&=~G[i];vals.append(i);col.append(c)
  for i,a in zip(vals[::-1],col[::-1]):
   if len(Q)+a<k:return
   dfs(P&G[i],Q+[i]);P&=~(1<<i)
 dfs((1<<len(G))-1,[])
 return out,nodes
def has(G,k,cap=1000000):
 nodes=0;sol=None;stopped=False
 def dfs(P,Q):
  nonlocal nodes,sol,stopped;nodes+=1
  if nodes>cap:stopped=True;return False
  if len(Q)==k:sol=Q;return True
  if len(Q)+P.bit_count()<k:return False
  vals=[];col=[];q=P;c=0
  while q:
   c+=1;z=q
   while z:
    b=z&-z;i=b.bit_length()-1;z^=b;q^=b;z&=~G[i];vals.append(i);col.append(c)
  for i,a in zip(vals[::-1],col[::-1]):
   if len(Q)+a<k:return False
   if dfs(P&G[i],Q+[i]):return True
   if stopped:return False
   P&=~(1<<i)
  return False
 yes=dfs((1<<len(G))-1,[])
 return 10 if yes else 0 if stopped else 20,nodes,sol
def run(outer,inner):
 ret=[i for i in range(7) if i not in (outer,inner)];G=[H[i] for i in ret];assert len({syn(w,G) for w in F5})==27
 K=[w for w in F5 if syn(w,G)==(0,0,0)];assert len(K)==9
 pools=[[w for w in F5 if add(syn(w,G),tuple(a*x%3 for x in H[inner])) in T] for a in range(3)];assert list(map(len,pools))==[54]*3
 A=pools[0];adj=graph(A,lambda x,y:hd(x,y)>=3);ok,n,_=has(adj,13);assert ok==20
 cl,nodes=enumclique(adj,12);S={tuple(sorted(A[j] for j in q)) for q in cl};assert len(S)==len(cl)
 seen=set();rep=[]
 for x in sorted(S):
  if x in seen:continue
  orb={tuple(sorted(add(w,t) for w in x)) for t in K};assert orb<=S;seen|=orb;rep.append((x,len(orb)))
 print('outer',outer,'inner',inner,'12-codes',len(S),'reps',len(rep),'enum nodes',nodes,flush=True)
 if len(rep)>2000:return [dict(rc=0)],None
 out=[];start=time.monotonic()
 for i,(X,mult) in enumerate(rep):
  # other colors differ from fixed12 in first coordinate, so tail distance>=2
  p=[(a,)+w for a in (1,2) for w in pools[a] if all(hd(w,x)>=2 for x in X)]
  G2=graph(p,lambda a,b:hd(a,b)>=3);rc,n,sol=has(G2,22,100000)
  out.append(dict(i=i,mult=mult,words=X,pool=len(p),rc=rc,nodes=n))
  if rc==10:
   S0=[(0,)+w for w in X]+[p[j] for j in sol];assert len(S0)==34 and all(hd(a,b)>=3 for a,b in combinations(S0,2));print('34-word slice witness',outer,inner,'rep',i,flush=True)
   return out,S0
 print('complete',outer,inner,'counts',[(r,sum(x['rc']==r for x in out)) for r in (0,10,20)],'secs',time.monotonic()-start,flush=True)
 return out,None

if __name__=='__main__':
 import sys
 R=json.load(open('/tmp/a373-seed6-all-slice-caps.json'));out=[];t=time.monotonic()
 for row in R:
  if row['excluded'] or row['proof']['k']!=5 or row['proof']['cap']!=12:continue
  T=[tuple(x) for x in row['T']];cc=row['coords'];rem=[a for a in range(7) if a not in cc]
  print('FAMILY',row['mask'],flush=True);closed=False;results=[]
  for outer,inner in [tuple(rem),tuple(rem[::-1])]:
   o,S=run(outer,inner);results.append(dict(outer=outer,inner=inner,results=o,witness=S))
   if S is None and all(x['rc']==20 for x in o):closed=True;break
  out.append(dict(mask=row['mask'],T=T,coords=cc,excluded=closed,results=results))
  print('family',row['mask'],'excluded',closed,'secs',time.monotonic()-t,flush=True)
  json.dump(out,open('/tmp/a373-seed6-all-nested-caps.json','w'))
 print('total',len(out),'excluded',sum(x['excluded'] for x in out),'seconds',time.monotonic()-t,flush=True)
