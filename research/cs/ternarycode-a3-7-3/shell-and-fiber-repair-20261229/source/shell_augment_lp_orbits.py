"""Exact rational-checked LP upper bounds on a shell augmentation of a fixed 99 code.
Relax X candidates and D old deletions; shared signed-pair clique and blocker capacity.
"""
from shell_augment import readw,canonical
from itertools import product,combinations
from collections import defaultdict
from fractions import Fraction as Q
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
import numpy as np,time,json
def build(W,center):
 V=(W-W[center])%3;old=[tuple(x) for x in V if any(x)];S=set(old);P=[w for w in product(range(3),repeat=7) if sum(x!=0 for x in w)==3 and w not in S];n=len(P);m=len(old);rows=[];rhs=[]
 def add(d,b):rows.append(d);rhs.append(b)
 U=np.array(P);Y=np.array(old);D=np.count_nonzero(U[:,None]!=Y[None,:],axis=2);G=defaultdict(list)
 for i,j in np.argwhere(D<3):add({i:1,n+j:-1},0);G[j].append(i)
 # Exact bound on mutually compatible weight3 words that can be blocked by one old word:
 # wt3/4 <=4; wt5 <=2; wt6/7 none. Verify each candidate subset graph separately below.
 D2=np.count_nonzero(U[:,None]!=U[None,:],axis=2)
 for j,ids in G.items():
  r=sum(x!=0 for x in old[j]);cap=4 if r<=4 else 2
  # Independent exact local clique cap verification: no compatible (cap+1)-set.
  def possible(a,k):
   if k==0:return True
   while len(a)>=k:
    v=a[0];a=a[1:]
    if possible([u for u in a if D2[u,v]>=3],k-1):return True
   return False
  assert not possible(ids,cap+1),(r,cap)
  add({**{i:1 for i in ids},n+j:-cap},0)
 # Every pair of signed coordinates appears at most once among added candidates.
 Qs=defaultdict(list);supports=defaultdict(list)
 for i,w in enumerate(P):
  s=[j for j,v in enumerate(w) if v];supports[tuple(s)].append(i)
  for a,b in combinations(s,2):Qs[(a,w[a],b,w[b])].append(i)
 for q in Qs.values():add({i:1 for i in q},1)
 for q in supports.values():add({i:1 for i in q},2)
 # Remaining same-support conflicts and other pair conflicts; shared pair cliques cover most.
 for i,j in np.argwhere(np.triu(D2<3,1)):add({i:1,j:1},1)
 # Strong conditional clique cuts: when a mutually conflicting group of
 # added candidates all blocks an old word, their sum is at most its deletion bit.
 adj=[sum(1<<j for j in range(n) if j!=i and D2[i,j]<3) for i in range(n)]
 maximal=[]
 def BK(R,P,X):
  if not(P|X):
   if len(R)>=2:maximal.append(tuple(R))
   return
  Z=P|X;pv=-1;best=-1
  while Z:
   bit=Z&-Z;Z-=bit;k=bit.bit_length()-1;z=(P&adj[k]).bit_count()
   if z>best:best=z;pv=k
  Q=P&~adj[pv]
  while Q:
   bit=Q&-Q;Q-=bit;k=bit.bit_length()-1;BK(R+[k],P&adj[k],X&adj[k]);P-=bit;X|=bit
 BK([], (1<<n)-1,0)
 for q in maximal:
  if len(q)>=3:add({i:1 for i in q},1)
 for j,ids in G.items():
  S=set(ids);Q={tuple(sorted(S&set(q))) for q in maximal if len(S&set(q))>=2}
  # Remove contained cliques, exact since all are nonnegative.
  Q=sorted(Q,key=len,reverse=True);seen=[]
  for q in Q:
   q=set(q)
   if any(q<=r for r in seen):continue
   seen.append(q);add({**{i:1 for i in q},n+j:-1},0)
 # total weight3 shell size <=28; original shell contributes unless deleted.
 shell=[n+j for j,w in enumerate(old) if sum(x!=0 for x in w)==3]
 add({**{i:1 for i in range(n)},**{j:-1 for j in shell}},28-len(shell))
 c=[-1]*n+[1]*m;A=lil_matrix((len(rows),n+m),dtype=float)
 for i,r in enumerate(rows):
  for j,v in r.items():A[i,j]=v
 return A.tocsr(),rhs,c,rows
def audit(res,rows,rhs,c):
 scale=1000000;y=[min(0,round(float(x)*scale)) for x in res.ineqlin.marginals]
 coef=[0 for _ in c]
 for v,r in zip(y,rows):
  if v:
   for j,x in r.items():coef[j]+=v*x
 upper=[min(0,x*scale-a) for x,a in zip(c,coef)]
 assert all(a+b<=x*scale for a,b,x in zip(coef,upper,c))
 lb=sum(v*b for v,b in zip(y,rhs))+sum(upper)
 return Q(lb,scale),dict(scale=scale,y=[(i,v) for i,v in enumerate(y) if v],upper=[(i,v) for i,v in enumerate(upper) if v])
if __name__=='__main__':
 records=[]
 J=json.load(open('/tmp/a373-shell-augment-center-orbits.json'));seeds={name:(W,deg) for name,W,deg in readw()}
 for rep in J['representatives']:
   name=rep['seed'];i=rep['center'];W,deg=seeds[name]
   t=time.monotonic();A,b,c,rows=build(W,int(i));r=linprog(c,A_ub=A,b_ub=b,bounds=[(0,1)]*len(c),method='highs');assert r.success
   lb,cert=audit(r,rows,b,c);ub=-lb;rec=dict(seed=name,center=int(i),degree=int(deg[i]),integer_gain_upper=ub.numerator//ub.denominator,exact_bound=str(ub),float_bound=float(ub),seconds=time.monotonic()-t);records.append(dict(**rec,certificate=cert));print(rec,flush=True)
 json.dump(records,open('/tmp/a373-shell-augment-lp-orbits-manifest.json','w'),indent=2)
