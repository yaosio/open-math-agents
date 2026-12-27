"""Global high-direction Walsh joint LP after cross cap5 of all 18/31 cuts.
For any m_g>=6, every character with chi(g)=1 has |W|<=11. In quotient g,
D double fibres and S0,S1 singleton fibres; even W=2X+U+V, odd Y=U-V.
"""
from itertools import product,combinations
from math import comb
import collections,time,json,numpy as np
from scipy.optimize import linprog
from a49_18_rect_farkas import K,mul
def data(t,Y0,origin=None):
 s=49-2*t;s1=(s-Y0)//2;s0=s-s1;L=154-t*t
 V=[]
 for x,w,y in product(range(-t,t+1,2),range(-11,14,4),range(-11,10,4)):
  # w,y lists both congruent1 mod4: -11,-7,-3,1,5,9,13 / no13
  W=w-2*x
  if (W+y)%2:continue
  u=(W+y)//2;v=(W-y)//2
  if abs(u)>s0 or (u-s0)%2 or abs(v)>s1 or (v-s1)%2:continue
  R=(w*w-2*x*x-45)//2
  if abs(R)>L or (R-L)%2:continue
  V.append((x,u,v,R,w,y))
 if not V:return [],[],[],[],[]
 Z=list(zip(*V));A=[];b=[];F=[];f=[]
 def eq(row,val):F.append(list(row));f.append(val)
 def le(row,val):A.append(list(row));b.append(val)
 eq([1]*len(V),511);eq(Z[3],-L)
 sizes=[t,s0,s1,L]
 for k,n in enumerate(sizes[:3]):
  eq([x*x for x in Z[k]],512*n-n*n)
 for i,j in combinations(range(3),2):eq([x*y for x,y in zip(Z[i],Z[j])],-sizes[i]*sizes[j])
 eq([w*w for w in Z[4]],512*(49+2*t)-49**2);eq([y*y for y in Z[5]],512*s-Y0**2)
 if origin is not None:
  for i,n in enumerate(sizes[:3]):eq(Z[i],512*int(origin==i)-n)
 else:
  for i,n in enumerate(sizes[:3]):le(Z[i],512-n);le([-x for x in Z[i]],n)
  le([sum(q[:3])for q in V],512-(t+s))
 # R counts nonnegative excess and at most L; weighted multiset MacWilliams.
 for deg in product(range(5),repeat=4):
  if sum(deg)>4 or sum(deg)<2 or any(k>n for k,n in zip(deg,sizes)):continue
  I=[i for i,k in enumerate(deg)if k]
  le([-mul(K(sizes[i],deg[i],(sizes[i]-q[i])//2)for i in I)for q in V],mul(comb(sizes[i],deg[i])for i in I))
 return V,A,b,F,f
def run(t,Y0,origin=None):
 V,A,b,F,f=data(t,Y0,origin)
 if not V:return 'empty',None
 AA=np.array(A,float);bb=np.array(b,float);FF=np.array(F,float);ff=np.array(f,float)
 sa=np.maximum(abs(AA).max(axis=1),abs(bb));sa[sa==0]=1
 sf=np.maximum(abs(FF).max(axis=1),abs(ff));sf[sf==0]=1
 X=AA/sa[:,None];Y=FF/sf[:,None]
 r=linprog(np.zeros(len(V)),A_ub=X,b_ub=bb/sa,A_eq=Y,b_eq=ff/sf,bounds=(0,None),method='highs')
 if r.success:return 'feasible',None
 r=linprog(np.r_[bb/sa,ff/sf,-ff/sf],A_ub=np.vstack([-np.vstack([X,Y,-Y]).T,np.ones(len(A)+2*len(F))]),b_ub=np.r_[np.zeros(len(V)),1],bounds=(0,None),method='highs')
 if not r.success or r.fun>=-1e-10:return 'uncertified',None
 x=r.x[:len(A)]/sa;z=(r.x[len(A):len(A)+len(F)]-r.x[len(A)+len(F):])/sf
 for M in [10**k for k in range(6,19,2)]:
  y=[max(0,int(round(v*M)))for v in x];w=[int(round(v*M))for v in z]
  vals=[sum(a[i]*v for a,v in zip(A,y))+sum(a[i]*v for a,v in zip(F,w))for i in range(len(V))]
  w[0]+=max(0,-min(vals));rhs=sum(a*v for a,v in zip(b,y))+sum(a*v for a,v in zip(f,w))
  if rhs<0:return 'certified',[y,w]
 return 'uncertified',None
if __name__=='__main__':
 out=[]
 for t in range(10,5,-1):
  for Y0 in range(-11,10,4):
   r,c=run(t,Y0);print(t,Y0,r,flush=True)
   if r in ('certified','empty'):out.append({'t':t,'Y0':Y0,'cert':c,'status':r})
 json.dump(out,open('a49-global-high-multiplicity-joint-certs.json','w'))
