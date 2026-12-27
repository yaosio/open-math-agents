from math import comb
from itertools import product
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
N=10
def K(n,k,w):
 return sum((-1)**i*comb(w,i)*comb(n-w,k-i)for i in range(max(0,k-(n-w)),min(k,w)+1))
def build(a):
 bs=(a,10-a);types=list(product(range(a+1),range(11-a)))
 even=[x for x in types if sum(x)%2==0];odd=[x for x in types if sum(x)%2]
 mult=lambda x:comb(a,x[0])*comb(10-a,x[1])
 S=[x for x in odd if sum(x)>1];R=[x for x in even if sum(x)>0]
 names=[];caps=[]
 def add(name,cap):names.append(name);caps.append(cap);return len(names)-1
 sv={x:add(('S',x),mult(x))for x in S}
 rv={x:[(add(('R',x,r,d),mult(x)),r,d) for r in range(19-2*(sum(x)==2)) for d in range(9 if sum(x)==2 else 11) if 0<=r+2-2*(sum(x)==2)-2*d<=15]for x in R}
 hv={}
 for x in types:
  k=sum(x);X=10-2*k;ga=x[0]%2
  opts=[(30,103,50)]if k==0 else [(-30,103,-50)]if k==10 else [(w-2*X,(w*w-2*X*X-46)//2,w)for w in range(-16,17,2)if w%4==(0 if ga else 2)and abs(w-2*X)<=30 and abs((w*w-2*X*X-46)//2)<=103]
  hv[x]=[(add(('H',x,s,r,w),mult(x)),s,r,w)for s,r,w in opts]
 psv={x:add(('SS',x),15*mult(x))for x in R}
 rows=[];rhs=[]
 def eq(d,b):rows.append(d);rhs.append(b)
 eq({i:1 for i in sv.values()},30)
 eq({i:r for x,V in rv.items()for i,r,d in V},103)
 for x,V in rv.items():eq({i:1 for i,r,d in V},mult(x))
 for x,L in hv.items():
  eq({i:1 for i,s,r,w in L},mult(x))
  coeff=lambda y:K(a,x[0],y[0])*K(10-a,x[1],y[1])
  row={i:coeff(y)for y,i in sv.items()};row.update({i:-s for i,s,r,w in L});eq(row,0)
  row={i:coeff(y)*r for y,V in rv.items()for i,r,d in V};row.update({i:-r for i,s,r,w in L});eq(row,0)
 # Whole Walsh transform on F2^10 duplicates true chars, S*S identity.
 eq({i:s*s for L in hv.values()for i,s,r,w in L},1024*30)
 row={i:r*r for L in hv.values()for i,s,r,w in L}
 row.update({i:-1024*r*r for y,V in rv.items()for i,r,d in V});eq(row,0)
 # R by physical orbit: exact 2 DS + SS + 2 DD -2.
 for y in R:
  row={i:r for i,r,d in rv[y]};row[psv[y]]=-1
  for j in range(2):
   for delta in [-1,1]:
    x=list(y);x[j]+=delta;x=tuple(x)
    if x not in sv:continue
    # each S point in x has # neighbors in y depending on direction
    c=x[j] if delta==1 else bs[j]-x[j]
    row[sv[x]]=row.get(sv[x],0)-2*c
  eq(row,0 if sum(y)==2 else -2*mult(y))
  row={i:d for i,r,d in rv[y]}
  for j in range(2):
   for delta in [-1,1]:
    x=list(y);x[j]+=delta;x=tuple(x)
    if x not in sv:continue
    c=x[j] if delta==1 else bs[j]-x[j]
    row[sv[x]]=row.get(sv[x],0)-c
  eq(row,0)
  # Orbit total actual S*S/2 by Krawtchouk transform of squares.
  row={i:s*s*K(a,y[0],x[0])*K(10-a,y[1],x[1])for x,L in hv.items()for i,s,r,w in L};row[psv[y]]=-2048;eq(row,0)
 eq({i:1 for i in psv.values()},435)
 row={i:d*(d-1)for y,V in rv.items()for i,r,d in V};row.update({i:-4 for y,i in psv.items() if sum(y)==2});eq(row,0)
 # all S weights by centroid parity: each gamma coord parity even/odd, aggregate.
 # parity constraints via additional nonnegative integer variables omitted in LP.
 E=np.zeros((len(rows),len(names)),dtype='int64')
 for j,d in enumerate(rows):
  for i,c in d.items():E[j,i]=c
 return E,np.array(rhs),caps,names
for a in range(0,11,2):
 E,b,caps,names=build(a);sc=np.maximum(1,np.max(abs(E),axis=1));L=E/sc[:,None];B=b/sc
 l=linprog(np.zeros(len(caps)),A_eq=L,b_eq=B,bounds=list(zip(np.zeros(len(caps)),caps)),method='highs')
 if not l.success:print(a,'LP',l.status,flush=True);continue
 m=milp(np.zeros(len(caps)),integrality=np.ones(len(caps)),bounds=Bounds(0,caps),constraints=[LinearConstraint(L,B,B)],options={'time_limit':3})
 if m.x is None:print(a,'MILP',m.status,flush=True)
 else:
  x=np.rint(m.x).astype(int);ok=np.all(E@x==b)
  print(a,'integer',ok,'S',[ (n[1],int(v))for n,v in zip(names,x)if n[0]=='S' and v],flush=True)
