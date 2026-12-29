"""Exact GF(2) consequences of forced differences and tight weighted triangles."""
from itertools import combinations
import json,sys,time
import numpy as np
from pathlib import Path
j=json.load(open(sys.argv[1]));cats=j['cats'];slots=j['slots'];X=[x for c,x,v in slots];idx={x:i for i,x in enumerate(X)}
P=np.array([cats[k][0] for k,x,v in slots]);S=np.array([cats[k][1] for k,x,v in slots]);n=len(X)
pc=np.array([i.bit_count() for i in range(16)])
B=np.count_nonzero(P[:,None]!=P[None,:],axis=-1)+pc[S[:,None]|S[None,:]]-3
var={x:{int(i):l for i,l in v.items()} for k,x,v in slots}
tight=[]
for a in range(n):
 for b in range(a+1,n):
  if B[a,b]<0:continue
  r=np.arange(b+1,n)
  ok=r[(B[a,r]>=0)&(B[b,r]>=0)&(pc[S[a]&S[b]&S[r]]>0)&(B[a,b]+B[a,r]+B[b,r]==pc[S[a]&S[b]&S[r]])]
  tight.extend((a,b,int(c)) for c in ok)
T=np.array(tight,dtype=np.int32);print('tight triangles',len(T),flush=True)
K0=json.load(open('/tmp/a373-k4-parity.json'));K=np.array([[idx[x] for x in q] for q,m in K0],dtype=np.int32);KM=[m for q,m in K0]
# Two-sign projection conflict graph as integer adjacency bitsets.
PG={}
for mask in [sum(1<<i for i in q) for q in combinations(range(4),2)]:
 adj=[0]*n
 ids=[i for i in range(n) if int(S[i])&mask==mask]
 for a,b in combinations(ids,2):
  if int(B[a,b])<mask.bit_count():adj[a]|=1<<b;adj[b]|=1<<a
 PG[mask]=adj

def proof(sel):
 present=np.zeros(n,dtype=bool);present[[idx[x] for x in sel]]=True;indices=np.flatnonzero(present)
 piv={};rows=0
 def add(row,core):
  nonlocal rows
  rows+=1
  while row>>1:
   k=row.bit_length()-1
   if k not in piv:piv[k]=(row,core);return None
   x,y=piv[k];row^=x;core|=y
  if row:return core
 def names(core):return [X[i] for i in range(n) if core>>i&1]
 seen=set()
 def pairrow(a,b,prov):
  A=var[X[a]];C=var[X[b]];common=set(A)&set(C)
  row=sum((1<<A[i])+(1<<C[i]) for i in common)|((len(common)-int(B[a,b]))%2)
  return add(row,prov)
 for a,b in combinations(indices,2):
  if B[a,b]<0:return [X[a],X[b]],rows,len(piv)
  if B[a,b]!=0:continue
  for i in set(var[X[a]])&set(var[X[b]]):
   row=(1<<var[X[a]][i])^(1<<var[X[b]][i])^1
   core=add(row,(1<<int(a))|(1<<int(b)))
   if core:return names(core),rows,len(piv)
 for a,b,c in T[np.all(present[T],axis=1)]:
  prov=(1<<int(a))|(1<<int(b))|(1<<int(c))
  for x,y in [(a,b),(a,c),(b,c)]:
   if B[x,y]==0 or (x,y) in seen:continue
   seen.add((x,y))
   core=pairrow(x,y,prov)
   if core:return names(core),rows,len(piv)
 pm=sum(1<<int(a) for a in indices)
 for i in np.flatnonzero(np.all(present[K],axis=1)):
  q=K[i];prov=sum(1<<int(a) for a in q)
  for m in KM[i]:
   for j in range(4):
    if m>>j&1:
     row=sum(1<<var[X[a]][j] for a in q)
     core=add(row,prov)
     if core:return names(core),rows,len(piv)
  # If a word is adjacent to three of the four distinct color representatives,
  # it must have exactly the projection of the fourth.
  for m in KM[i]:
   adj=PG[m]
   for a in q:
    pool=pm&~prov
    for b in q:
     if b!=a:pool&=adj[b]
    while pool:
     bit=pool&-pool;pool^=bit;z=bit.bit_length()-1
     for j in range(4):
      if m>>j&1:
       row=(1<<var[X[a]][j])^(1<<var[X[z]][j])
       core=add(row,prov|bit)
       if core:return names(core),rows,len(piv)
 return None,rows,len(piv)
if __name__=='__main__':
 base='/tmp/a373-two-center-board'
 for rec in json.load(open(base+'.manifest.json')):
  t=time.monotonic();k,r,p=proof(rec['selected'])
  print('master',rec['iteration'],'core',None if k is None else len(k),'equations',r,'rank',p,'seconds',round(time.monotonic()-t,4),flush=True)
 # The first few add-one variants of each seed are all independently refuted.
 yes=tot=0;comps=[]
 for rec in json.load(open('/tmp/a373-two-center-more-board.seedgroups.json')):
  for opt in rec['options'][:5]:
   k,r,p=proof(rec['base']+[opt]);tot+=1
   if k is not None:yes+=1;comps.append(len(k))
 print('seed add-one sample',yes,'of',tot,'linear refutations, min core',min(comps) if comps else None,flush=True)
