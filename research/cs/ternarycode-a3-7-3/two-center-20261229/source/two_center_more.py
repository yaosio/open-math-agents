"""Unrestricted candidate search around a maximal-edge-degree distance-three anchor pair."""
from itertools import product,combinations
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
import json,sys,time,subprocess
import numpy as np
from scipy.sparse import coo_matrix,vstack,csr_matrix
from scipy.optimize import milp,Bounds,LinearConstraint
from cnf_counter import CNF
mode=sys.argv[1] if len(sys.argv)>1 else 'board'
from math import comb
data=json.load(open('/tmp/a373-unrestricted-occupancy.json'))
keys=data['keys'];idx={s:i for i,s in enumerate(keys)}
AA=np.array(data['rows']);BB=np.array(data['rhs'])
cats=[];slots=[];D=defaultdict(list);C=CNF(0);cap={0:1,1:1,2:1,3:2,4:2}
for p in product(range(3),repeat=3):
 for u in range(16):
  s=(u<<3)|sum(1<<i for i,v in enumerate(p) if v!=0)
  t=(u<<3)|sum(1<<i for i,v in enumerate(p) if v!=1)
  if min(s.bit_count(),t.bit_count())<3:continue
  j=len(cats);cats.append((p,u,s,t));ss=[]
  for k in range(cap[u.bit_count()]):
   x=C.var();sg={i:C.var() for i in range(4) if u>>i&1};slots.append((j,x,sg));ss.append((x,sg));D[j].append(x)
  for (x,a),(y,b) in zip(ss,ss[1:]):
   C.add(-y,x);e=y
   for i in a:
    C.add(-e,-a[i],b[i]);z=C.var();C.add(-z,e);C.add(-z,-a[i],b[i]);C.add(-z,a[i],-b[i]);C.add(-e,-a[i],-b[i],z);C.add(-e,a[i],b[i],z);e=z
   C.add(-e)
# Exact remaining four-sign compatibility.
pairs=0
for (j,x,a),(k,y,b) in combinations(slots,2):
 p,u,*_=cats[j];q,v,*_=cats[k]
 d=sum(i!=l for i,l in zip(p,q))+(u^v).bit_count()
 if d>=3:continue
 need=3-d;isect=[i for i in a if i in b]
 if len(isect)<need:C.add(-x,-y);continue
 vv=[]
 for i in isect:
  A0,B0=a[i],b[i];z=C.var()
  C.add(-A0,-B0,-z);C.add(A0,B0,-z);C.add(-A0,B0,z);C.add(A0,-B0,z);vv.append(z)
 for sub in combinations(vv,len(vv)-need+1):C.add(-x,-y,*sub)
 pairs+=1
base=Path(f'/tmp/a373-two-center-more-{mode}')
C.dump(Path(str(base)+'.sign.cnf'));json.dump(dict(cats=cats,slots=slots),open(str(base)+'.slots','w'))
print('two-center categories',len(cats),'slots',len(slots),'sign vars',C.n,'clauses',len(C.C),'pairs',pairs,flush=True)
# Master uses binary occupancy for categories and each normalized center support.
xs=[x for j,x,sg in slots];ix={x:i for i,x in enumerate(xs)}
G=[{},{}];N=len(xs);bc={3:2,4:2,5:4,6:8,7:16}
for h in range(2):
 for s in keys:
  G[h][s]=list(range(N,N+bc[s.bit_count()]));N+=bc[s.bit_count()]
rows=[];lb=[];ub=[]
def add(v,lo=-np.inf,hi=np.inf):
 if v:rows.append(v);lb.append(lo);ub.append(hi)
def cut(seq):add(dict.fromkeys(seq,1),hi=len(set(seq))-1)
add(dict.fromkeys(range(len(xs)),1),98,98)
for ss in D.values():
 for x,y in zip(ss,ss[1:]):add({ix[y]:1,ix[x]:-1},hi=0)
for p in product(range(3),repeat=3):
 add({ix[x]:1 for j,x,_ in slots if cats[j][0]==p},hi=9-int(p in [(0,0,0),(1,1,1)]))
for h in range(2):
 for s in keys:
  ss=G[h][s]
  row={i:1 for i in ss}
  for j,x,_ in slots:
   if cats[j][2+h]==s:row[ix[x]]=-1
  add(row,int(s==7),int(s==7))
  for x,y in zip(ss,ss[1:]):add({y:1,x:-1},hi=0)
 for ri,(a,b) in enumerate(zip(AA,BB)):
  if h==1 and ri==len(BB)-1:continue # >=14 only on the first chosen center
  add({i:int(v) for s,v in zip(keys,a) if v for i in G[h][s]},hi=int(b))
# At least one distance3 edge has endpoint-degree sum >=27 by Cauchy-Schwarz:
# sum over edges of endpoint degree sum equals sum_v deg(v)^2 >= (2E)^2/M.
add({i:1 for h in range(2) for s in keys if s.bit_count()==3 for i in G[h][s]},lo=27)
# All unrestricted mathematical support constraints around BOTH anchors.
for g in G:
 for v,vs in g.items():
  w=v.bit_count()
  if w==3:
   for u in keys:
    if u.bit_count()==4 and u&v==v:cut([vs[1],g[u][0]])
  if w==4:
   faces=[u for u in keys if u.bit_count()==3 and u&v==u]
   cut([vs[1]]+[g[u][0] for u in faces])
  if w==5:
   f4=[u for u in keys if u.bit_count()==4 and u&v==u];f3=[u for u in keys if u.bit_count()==3 and u&v==u]
   for a,b in combinations(f4,2):cut([vs[3],g[a][0],g[b][0]])
   for a,b,c in combinations(f3,3):cut([vs[3],g[a][1],g[b][1],g[c][1]])
   for u in f4:
    for t in f3:
     if t&u==t:
      cut([vs[3],g[u][0],g[t][1]]);cut([vs[2],g[u][1],g[t][0]])
   for u in keys:
    if u.bit_count()==6 and u&v==v:cut([vs[2],g[u][5]]);cut([vs[3],g[u][4]])
  if w==6:
   for u in keys:
    if u.bit_count()==5 and u&v==u:
     for k in range(5,9):cut([vs[k-1],g[u][8-k]])
   for k,lim in [(5,11),(6,10),(7,9),(8,8)]:cut([vs[k-1],g[127][lim]])
  if w==7:
   for u in keys:
    if u.bit_count()==6:cut([vs[15],g[u][0]])
 for l in open('/tmp/a373-odd-triangle-cycles.txt'):
  cut([g[int(s)][1] for s in l.split()])
# Direct mixed-alphabet cylinders: restrict prefix symbols and suffix coordinates
# to zero, nonzero binary, or unrestricted ternary. Exact per-cylinder capacity.
if mode=="board":
 mixed={(1,6):70,(2,5):52}
else:mixed={(1,6):76,(2,5):54}
mixed.update({(1,1):1,(1,2):2,(1,3):6,(1,4):12,(1,5):33,
 (2,1):2,(2,2):4,(2,3):9,(2,4):22,
 (3,1):3,(3,2):6,(3,3):18,(3,4):42,
 (4,1):6,(4,2):12,(4,3):28,
 (5,1):8,(5,2):22,(6,1):16})
for n in range(8):
 mixed[(0,n)]=[1,1,1,3,9,18,38,111][n]
 mixed[(n,0)]=[1,1,1,2,2,4,8,16][n]
# For each prefix mask, cache the matching category bitset.
pm=[sum(1<<j for j,(p,u,s,t) in enumerate(cats) if all(mask>>a&1 for mask,a in zip(q,p))) for q in product(range(1,8),repeat=3)]
pats=list(product(range(1,8),repeat=3))
smasks=list(product((1,2,3),repeat=4))
sm=[sum(1<<j for j,(p,u,s,t) in enumerate(cats) if all(mask>>((u>>i)&1)&1 for i,mask in enumerate(q))) for q in smasks]
seen_cylinder={}
for i,q in enumerate(pats):
 dims=[v.bit_count() for v in q]
 fixed0=all(v&1 for v in q);fixed1=all(v&2 for v in q)
 for j,r in enumerate(smasks):
  m=dims.count(2)+r.count(2);n=dims.count(3)+r.count(3)
  if m+n>7:continue
  cap0=mixed.get((m,n))
  if cap0 is None:continue
  if mode=="board" and m==0 and n==6:cap0=37
  if all(v&1 for v in r): cap0-=int(fixed0)+int(fixed1)
  b=pm[i]&sm[j]
  if b:seen_cylinder[b]=min(seen_cylinder.get(b,cap0),cap0)
for mask,cap0 in seen_cylinder.items():
 row={}
 while mask:
  bit=mask&-mask;j=bit.bit_length()-1;mask^=bit
  for x in D[j]:row[ix[x]]=1
 if len(row)>cap0:add(row,hi=cap0)
print('direct cylinder groups',len(seen_cylinder),flush=True)
# Punctured projections preserve exact prefix symbols and suffix nonzero masks.
for rm in range(1,128):
 n=rm.bit_count()
 if n>6:continue
 lim={1:1,2:1,3:3,4:9,5:18,6:38}[n]
 fpre=[i for i in range(3) if not(rm>>i&1)]
 fsuf=15^(rm>>3)
 groups=defaultdict(dict)
 for j,x,sg in slots:
  p,u,*_=cats[j];key=(tuple(p[i] for i in fpre),u&fsuf);groups[key][ix[x]]=1
 for (p,u),row in groups.items():
  cap0=lim*2**u.bit_count()
  if u==0:cap0-=int(all(x==0 for x in p))+int(all(x==1 for x in p))
  if len(row)>cap0:add(row,hi=cap0)
# Neighboring prefix triple fibers: binary/ternary pair cap and perfect ternary 4-code extension.
for p,q in combinations(list(product(range(3),repeat=3)),2):
 if sum(a!=b for a,b in zip(p,q))!=1:continue
 P=[ix[x] for j,x,_ in slots if cats[j][0]==p];Q=[ix[x] for j,x,_ in slots if cats[j][0]==q]
 a0=int(p in [(0,0,0),(1,1,1)]);b0=int(q in [(0,0,0),(1,1,1)])
 add(dict.fromkeys(P+Q,1),hi=12-a0-b0)
 # if prefix group has >=7, its adjacent groups <=2; write weighted group constraints.
 # General inequality p<=6 or q<=2 requires threshold vars; use valid aggregate p+q <=12 already above.
# Pair-category exact occupancy caps (same prefix fully specified; at most two signs per suffix support).
@lru_cache(None)
def pair_cap(u,v,d):
 def words(mask):
  return [z for z in range(16) if z&mask==z]
 P=words(u);Q=words(v);a=cap[u.bit_count()];b=cap[v.bit_count()];inter=u&v
 def cross(x,y):return d+((x^y)&inter).bit_count()>=3
 for z in range(a+b,0,-1):
  for k in range(max(0,z-b),min(a,z)+1):
   l=z-k
   for S in combinations(P,k):
    if any((x^y).bit_count()<3 for x,y in combinations(S,2)):continue
    R=[y for y in Q if all(cross(x,y) for x in S)]
    if any(all((x^y).bit_count()>=3 for x,y in combinations(U,2)) for U in combinations(R,l)):return z
 return 0
ncut=0
for j,k in combinations(range(len(cats)),2):
 p,u,*_=cats[j];q,v,*_=cats[k];d=sum(x!=y for x,y in zip(p,q))+(u^v).bit_count()
 if d>=3:continue
 z=pair_cap(u,v,d)
 if z<len(D[j])+len(D[k]):
  add({ix[x]:1 for x in D[j]+D[k]},hi=z);ncut+=1
print('category-pair cuts',ncut,'master vars',N,'rows',len(rows),flush=True)
# Merge identical sparse inequalities and discard box-redundant constraints.
uniq={}
for row,l,u in zip(rows,lb,ub):
 q=tuple(sorted(row.items()))
 l0,u0=uniq.get(q,(-np.inf,np.inf));uniq[q]=(max(l,l0),min(u,u0))
rows=[];lb=[];ub=[]
for q,(l,u) in uniq.items():
 if l<=sum(min(v,0) for i,v in q) and u>=sum(max(v,0) for i,v in q):continue
 rows.append(dict(q));lb.append(l);ub.append(u)
print('deduplicated',len(rows),'rows',flush=True)
rr=[];cc=[];vv=[]
for j,row in enumerate(rows):
 for i,v in row.items():rr.append(j);cc.append(i);vv.append(v)
A=coo_matrix((vv,(rr,cc)),shape=(len(rows),N)).tocsr()
np.savez_compressed(str(base)+'.master.npz',r=np.array(rr),c=np.array(cc),v=np.array(vv),shape=np.array(A.shape),lb=np.array(lb),ub=np.array(ub))
print('master saved',flush=True)
