"""Conditional cap11, nonzero centroid 19/30 exact split-excess LP certificates."""
import itertools,collections,json,time
from math import comb
import numpy as np
from scipy.optimize import linprog
from a49_18_rect_farkas import K,mul
def data(S,j):
 B,T,E=30,19,58;D=(E-S)//2;C=(19*S-482)//2
 ns=[S-j,D-j,j];energy=S+4*D+4*j
 V=[]
 for x,y,u in itertools.product(range(-30,31,2),range(-17,20,4),range(-S,S+1,2)):
  if x%4!=u%4 or abs(x)+abs(y)>11 or abs(x*y)>58:continue
  p=x*y;v=(p-u)//2;w=(u*y+x)//2
  if abs(v)>D or v%2!=D%2 or abs(w)>C or w%2!=C%2:continue
  pol=(x*x-4*(x%4==2))*(y-3)*(y+1)
  if pol>512*(energy-110):continue
  for z3 in range(-ns[2],ns[2]+1,2):
   z1=u-z3;z2=v-z3
   if abs(z1)<=ns[0] and (z1-ns[0])%2==0 and abs(z2)<=ns[1] and (z2-ns[1])%2==0:V.append((x,y,u,v,w,p,z1,z2,z3))
 if not V:return V,[],[],[],[]
 A=[];b=[];F=[];f=[];Z=list(zip(*V))
 def eq(row,val):F.append(list(row));f.append(val)
 def le(row,val):A.append(list(row));b.append(val)
 eq([1]*len(V),511);eq([int(x%4==2)for x in Z[0]],255)
 for k,n in [(0,B),(1,T),(2,S),(3,D),(5,E),*[(6+i,n)for i,n in enumerate(ns)]]:
  eq([a*a for a in Z[k]],512*(energy if k==5 else n)-n*n)
 eq([u*v for u,v in zip(Z[2],Z[3])],512*j-S*D)
 eq([x*w for x,w in zip(Z[0],Z[4])],512*(S+j)-B*C)
 for a,k in itertools.combinations(range(3),2):eq([x*y for x,y in zip(Z[6+a],Z[6+k])],-ns[a]*ns[k])
 # Since e(B) >=0 and <=(energy-110)/2, each excess class overlap bounded.
 for k,n in enumerate(ns):
  row=[x*z for x,z in zip(Z[0],Z[6+k])]
  if energy==110:eq(row,-B*n)
  else:le([-a for a in row],B*n);le(row,512*min(n,(energy-110)//(2*(k+1)))-B*n)
 # Sum exact polynomial cost and 2*e(B) <= energy-110.
 le([(x*x-4*(x%4==2))*(y-3)*(y+1)+2*x*p for x,y,u,v,w,p,*_ in V],512*(energy-110)-2*B*E)
 # H=ann(s) internal pair norm sum: total m_B(s)+m_T(s)<=4.
 x2=[x*x*(x%4==2)for x in Z[0]];y2=[y*y*(x%4==2)for x,y in zip(Z[0],Z[1])]
 le([a+c for a,c in zip(x2,y2)],256*(49+8)-B*B-T*T)
 le([-a for a in x2],-(256*B-B*B));le([-a for a in y2],-(256*T-T*T))
 sizes=[B,T,S,D,C];inds=list(range(5))
 for deg in itertools.product(range(5),repeat=len(sizes)):
  if sum(deg)>4 or sum(deg)==0 or any(k>n for k,n in zip(deg,sizes)):continue
  I=[i for i,k in enumerate(deg)if k]
  le([-mul(K(sizes[i],deg[i],(sizes[i]-q[inds[i]])//2)for i in I)for q in V],mul(comb(sizes[i],deg[i])for i in I))
 sizes=[B,T,C,*ns];inds=[0,1,4,6,7,8]
 for deg in itertools.product(range(5),repeat=len(sizes)):
  if sum(deg)>4 or sum(deg)<2 or any(k>n for k,n in zip(deg,sizes)):continue
  I=[i for i,k in enumerate(deg)if k]
  le([-mul(K(sizes[i],deg[i],(sizes[i]-q[inds[i]])//2)for i in I)for q in V],mul(comb(sizes[i],deg[i])for i in I))
 return V,A,b,F,f
def run(S,j):
 V,A,b,F,f=data(S,j)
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
 certs=[]
 for S in (38,34,30):
  D=(58-S)//2
  for j in range(D+1):
   E=S+4*D+4*j
   if E<110 or S==30 and j>12:continue
   t=time.monotonic();status,c=run(S,j);print(S,j,E,status,round(time.monotonic()-t,2),flush=True)
   if status in ('certified','empty'):certs.append({'S':S,'j':j,'status':status,'cert':c})
 json.dump(certs,open('a49-19-30-nonzero-split-moment-certs.json','w'))
