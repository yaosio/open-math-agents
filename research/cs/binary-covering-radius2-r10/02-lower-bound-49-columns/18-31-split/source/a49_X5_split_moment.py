"""Exact integer dual LP screen separating four cross-excess multiplicity sets."""
from a49_18_nonzero_moment_lp import base,eq
from a49_18_rect_farkas import K,mul
from itertools import product,combinations
from math import comb
import collections,json,time,numpy as np
from scipy.optimize import linprog
def setup(S,h):
 old,A0,b0=base(S);n1,n2,n3,n4=h[:4];ns=[n1,n2,n3,n4];V=[];idx=[]
 E=sum((i+1)**2*c for i,c in enumerate(h))
 for i,(x,y,u,v,w,p)in enumerate(old):
  # every Walsh polynomial cost nonnegative, at most entire slack
  if (x*x-4*(x%4==2))*(y-3)*(y+1)>512*(E-98):continue
  for z3,z4 in product(range(-n3,n3+1,2),range(-n4,n4+1,2)):
   z1=u-z3;z2=v-z3-2*z4
   if abs(z1)<=n1 and (z1-n1)%2==0 and abs(z2)<=n2 and (z2-n2)%2==0:
    V.append((x,y,u,v,w,p,z1,z2,z3,z4));idx.append(i)
 A=[[r[i]for i in idx]for r in A0];b=b0.copy()
 F,f,_=eq(S,h,V)
 # F assumes first 6 columns exactly previous types, works on extension.
 zcols=list(zip(*V))
 for j,n in enumerate(ns):
  z=zcols[6+j]
  F.append([a*a for a in z]);f.append(512*n-n*n)
  # B intersection nonnegative; e(B)=0 at E98.
  row=[x*zj for x,zj in zip(zcols[0],z)]
  if E==98:F.append(row);f.append(-18*n)
  else:
   A.append([-a for a in row]);b.append(18*n)
   A.append(row);b.append(512*min(n,(E-98)//(2*(j+1)))-18*n)
 for j,k in combinations(range(4),2):
  F.append([x*y for x,y in zip(zcols[6+j],zcols[6+k])]);f.append(-ns[j]*ns[k])
 A.append([(x*x-4*(x%4==2))*(y-3)*(y+1)+2*x*p for x,y,u,v,w,p,*_ in V]);b.append(512*(E-98)-2*18*46)
 # individual indicator first moments, and joint Krawtchouk inequalities up to total degree4.
 sizes=[18,31,(31*S-494)//2,*ns];inds=[0,1,4,6,7,8,9]
 # first moments not known: presence of zero may differ, use Krawtchouk positivity only.
 for deg in product(range(5),repeat=7):
  d=sum(deg)
  if d<2 or d>4 or any(k>n for k,n in zip(deg,sizes)):continue
  I=[j for j,k in enumerate(deg)if k]
  row=[-mul(K(sizes[j],deg[j],(sizes[j]-q[inds[j]])//2)for j in I)for q in V]
  A.append(row);b.append(mul(comb(sizes[j],deg[j])for j in I))
 return V,A,b,F,f
def run(S,h):
 V,A,b,F,f=setup(S,h)
 if not V:return 'empty',None,len(V)
 AA=np.asarray(A,float);bb=np.asarray(b,float);FF=np.asarray(F,float);ff=np.asarray(f,float)
 sa=np.maximum(abs(AA).max(axis=1),abs(bb));sa[sa==0]=1
 sf=np.maximum(abs(FF).max(axis=1),abs(ff));sf[sf==0]=1
 X=AA/sa[:,None];Y=FF/sf[:,None]
 r=linprog(np.zeros(len(V)),A_ub=X,b_ub=bb/sa,A_eq=Y,b_eq=ff/sf,bounds=(0,None),method='highs')
 if r.success:return 'feasible',None,len(V)
 r=linprog(np.r_[bb/sa,ff/sf,-ff/sf],A_ub=np.vstack([-np.vstack([X,Y,-Y]).T,np.ones(len(A)+2*len(F))]),b_ub=np.r_[np.zeros(len(V)),1],bounds=(0,None),method='highs')
 if not r.success or r.fun>=-1e-10:return 'uncertified',None,len(V)
 x=r.x[:len(A)]/sa;z=(r.x[len(A):len(A)+len(F)]-r.x[len(A)+len(F):])/sf
 for M in [10**k for k in range(6,19,2)]:
  y=[max(0,int(round(v*M)))for v in x];w=[int(round(v*M))for v in z]
  vals=[sum(a[i]*v for a,v in zip(A,y))+sum(a[i]*v for a,v in zip(F,w))for i in range(len(V))]
  w[0]+=max(0,-min(vals));rhs=sum(a*v for a,v in zip(b,y))+sum(a*v for a,v in zip(f,w))
  if rhs<0:return 'certified',[y,w],len(V)
 return 'uncertified',None,len(V)
if __name__=='__main__':
 D=json.load(open('a49-X5-corrected-plane-LP-rem.json'));certs=[];out={}
 for S,H in D.items():
  stats=collections.Counter();rem=[];start=time.monotonic()
  for h in H:
   status,c,n=run(int(S),h);stats[status]+=1
   if status in ('certified','empty'):certs.append({'S':int(S),'h':h,'cert':c,'status':status});print('ELIM',S,h[:4],status,n,flush=True)
   else:rem.append(h)
  print(S,stats,len(H),'->',len(rem),'seconds',round(time.monotonic()-start,2),flush=True)
  out[S]=rem;json.dump(certs,open('a49-X5-split-moment-certs.json','w'));json.dump(out,open('a49-X5-split-moment-rem.json','w'))
