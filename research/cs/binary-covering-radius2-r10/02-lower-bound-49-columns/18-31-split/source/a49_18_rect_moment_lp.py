"""Exploratory hist-specific exact moments, LP only (no certified exclusion yet)."""
from itertools import product
from math import comb
from functools import lru_cache
import json,time
import numpy as np
from scipy.optimize import linprog
@lru_cache(None)
def K(n,j,w):
 return sum((-1)**i*comb(w,i)*comb(n-w,j-i)for i in range(max(0,j-(n-w)),min(j,w)+1))
def build(S):
 B,T,E=18,31,46;D=(E-S)//2;C=(31*S-494)//2
 V=[]
 for x,y,u in product(range(-18,19,2),range(-29,32,4),range(-S,S+1,4)):
  if x%4!=2 or abs(x)+abs(y)>13 or abs(x*y)>46:continue
  v=(x*y-u)//2;w=(u*y+x)//2
  if abs(v)>D or v%2!=D%2 or abs(w)>C or w%2!=C%2:continue
  V.append((x,y,u,v,w,x*y))
 sizes=[B,T,S,D,C,E];A=[];b=[]
 for deg in product(range(4),repeat=5):
  if sum(deg)>3:continue
  A.append([-int(np.prod([K(sizes[j],k,(sizes[j]-q[j])//2)for j,k in enumerate(deg)],dtype=object))for q in V])
  b.append(int(np.prod([comb(sizes[j],k)for j,k in enumerate(deg)],dtype=object)))
 A=np.array(A,float);b=np.array(b,float);scale=np.maximum(np.abs(A).max(axis=1),abs(b));scale[scale==0]=1
 return V,A/scale[:,None],b/scale
def run(S,h,data):
 E=46;D=(46-S)//2;C=(31*S-494)//2
 dsq=sum(((i+1)//2)**2*v for i,v in enumerate(h));DOn=sum(((i+1)//2)*v for i,v in enumerate(h)if (i+1)%2);esq=sum((i+1)**2*v for i,v in enumerate(h))
 if S==18 and D-DOn<2:return 'square'
 V,A,b=data
 F=[[1]*len(V),[q[0]**2 for q in V],[q[1]**2 for q in V],[q[2]**2 for q in V],[q[3]**2 for q in V],[q[5]**2 for q in V],[q[2]*q[3]for q in V],[q[0]*q[4]for q in V]]
 f=[511,512*18-18**2,512*31-31**2,512*S-S*S,512*dsq-D*D,512*esq-46**2,512*DOn-S*D,512*(S+DOn)-18*C]
 F=np.array(F,float);f=np.array(f,float);scale=np.maximum(np.abs(F).max(axis=1),abs(f));scale[scale==0]=1
 r=linprog(np.zeros(len(V)),A_ub=A,b_ub=b,A_eq=F/scale[:,None],b_eq=f/scale,bounds=(0,None),method='highs')
 return 'feasible'if r.success else 'LP-infeasible'if r.status==2 else str(r.status)
if __name__=='__main__':
 R=json.load(open('a49-rect-colored-survivors.json'));from collections import Counter
 for S in [18,22]:
  data=build(S);counts=Counter();st=time.monotonic()
  for i,v in enumerate(R[str(S)]):
   counts[run(S,v['h'],data)]+=1
  print(S,'types',len(data[0]),counts,'seconds',time.monotonic()-st,flush=True)
