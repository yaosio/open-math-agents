"""Produce exact integer Farkas certificates for cross-excess histogram LP."""
from itertools import product
from math import comb
from functools import lru_cache
import json,time
@lru_cache(None)
def K(n,j,w):
 return sum((-1)**i*comb(w,i)*comb(n-w,j-i)for i in range(max(0,j-(n-w)),min(j,w)+1))
def mul(values):
 v=1
 for x in values:v*=x
 return v
def base(S):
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
  A.append([-mul(K(sizes[j],k,(sizes[j]-q[j])//2)for j,k in enumerate(deg))for q in V])
  b.append(mul(comb(sizes[j],k)for j,k in enumerate(deg)))
 return V,A,b
def eq(S,h,V):
 D=(46-S)//2;C=(31*S-494)//2
 dsq=sum(((i+1)//2)**2*v for i,v in enumerate(h));DOn=sum(((i+1)//2)*v for i,v in enumerate(h)if (i+1)%2);esq=sum((i+1)**2*v for i,v in enumerate(h))
 F=[[1]*len(V),[q[0]**2 for q in V],[q[1]**2 for q in V],[q[2]**2 for q in V],[q[3]**2 for q in V],[q[5]**2 for q in V],[q[2]*q[3]for q in V],[q[0]*q[4]for q in V]]
 f=[511,512*18-18**2,512*31-31**2,512*S-S*S,512*dsq-D*D,512*esq-46**2,512*DOn-S*D,512*(S+DOn)-18*C]
 return F,f,DOn
def verify(S,h,c):
 V,A,b=base(S);F,f,_=eq(S,h,V);y,z=c
 assert len(y)==len(A) and len(z)==len(F) and all(isinstance(x,int)and x>=0 for x in y)and all(isinstance(x,int)for x in z)
 D=[sum(a[i]*v for a,v in zip(A,y))+sum(a[i]*v for a,v in zip(F,z)) for i in range(len(V))]
 lower=min(D);rhs=sum(x*y for x,y in zip(b,y))+sum(x*y for x,y in zip(f,z))
 assert lower>=0 and rhs<0,(lower,rhs)
 return rhs
def cert(S,h,data):
 import numpy as np
 from scipy.optimize import linprog
 V,A,b=data;F,f,Do=eq(S,h,V)
 if S==18 and (46-S)//2-Do<2:return 'square',None
 sa=np.maximum(np.abs(A).max(axis=1),np.abs(b));sa[sa==0]=1
 sf=np.maximum(np.abs(F).max(axis=1),np.abs(f));sf[sf==0]=1
 X=np.array([a/s for a,s in zip(np.array(A,float),sa)]);Y=np.array([a/s for a,s in zip(np.array(F,float),sf)])
 bb=np.array(b,float)/sa;ff=np.array(f,float)/sf
 r=linprog(np.r_[bb,ff,-ff],A_ub=np.vstack([-np.vstack([X,Y,-Y]).T,np.ones(len(A)+2*len(F))]),b_ub=np.r_[np.zeros(len(V)),1],bounds=(0,None),method='highs')
 if not r.success or r.fun>=-1e-10:return 'not certified',None
 x=r.x[:len(A)]/sa;z=(r.x[len(A):len(A)+len(F)]-r.x[len(A)+len(F):])/sf
 for M in [10**k for k in range(6,18,2)]:
  yy=[max(0,int(round(v*M)))for v in x];zz=[int(round(v*M))for v in z]
  vals=[sum(a[i]*v for a,v in zip(A,yy))+sum(a[i]*v for a,v in zip(F,zz))for i in range(len(V))]
  zz[0]+=max(0,-min(vals))
  rhs=sum(a*v for a,v in zip(b,yy))+sum(a*v for a,v in zip(f,zz))
  if rhs<0:
   verify(S,h,(yy,zz));return 'certificate',[yy,zz]
 return 'not certified',None
if __name__=='__main__':
 from collections import Counter
 R=json.load(open('a49-rect-colored-survivors.json'));out=[];remain=[]
 for S in (18,22):
  st=Counter();t=time.monotonic();data=base(S)
  for obj in R[str(S)]:
   h=obj['h'];ok,c=cert(S,h,data);st[ok]+=1
   if c is not None:out.append({'S':S,'h':h,'cert':c})
   elif ok=='not certified':remain.append({'S':S,'h':h})
  print(S,st,'seconds',time.monotonic()-t,flush=True)
 json.dump(out,open('a49-18-rect-farkas-certificates.json','w'));json.dump(remain,open('a49-18-rect-final-hists.json','w'))
