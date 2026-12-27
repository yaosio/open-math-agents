"""Nonzero-centroid 18/31 histogram Fourier relaxation."""
from a49_18_rect_farkas import K,mul
from itertools import product
from math import comb
import numpy as np,json,time
from scipy.optimize import linprog
from collections import Counter

def base(S):
 B,T,E=18,31,46;D=(E-S)//2;C=(31*S-494)//2
 V=[]
 for x,y,u in product(range(-18,19,2),range(-29,32,4),range(-S,S+1,2)):
  if x%4!=u%4 or abs(x)+abs(y)>13 or abs(x*y)>46:continue
  v=(x*y-u)//2;w=(u*y+x)//2
  if abs(v)>D or v%2!=D%2 or abs(w)>C or w%2!=C%2:continue
  V.append((x,y,u,v,w,x*y))
 sizes=[B,T,S,D,C,E];A=[];b=[]
 for deg in product(range(4),repeat=5):
  if sum(deg)>3:continue
  A.append([-mul(K(sizes[j],k,(sizes[j]-q[j])//2)for j,k in enumerate(deg))for q in V])
  b.append(mul(comb(sizes[j],k)for j,k in enumerate(deg)))
 # H=ann(s), |H_nontriv|=255. m_B(s)≤7 and m_B+m_T≤10.
 x2=[q[0]**2*(q[0]%4==2)for q in V];y2=[q[1]**2*(q[0]%4==2)for q in V]
 A.extend([x2,y2,[a+c for a,c in zip(x2,y2)],[-a for a in x2],[-a for a in y2]])
 b.extend([256*(18+14)-18**2,256*(31+20)-31**2,256*(49+20)-18**2-31**2,-(256*18-18**2),-(256*31-31**2)])
 return V,A,b
def eq(S,h,V):
 from a49_18_rect_farkas import eq as e
 F,f,Do=e(S,h,V);F.append([int(q[0]%4==2)for q in V]);f.append(255);return F,f,Do
def setup(S):
 V,A,b=base(S);AA=np.array(A,float);bb=np.array(b,float);ss=np.maximum(np.max(abs(AA),axis=1),abs(bb));ss[ss==0]=1;AA/=ss[:,None];bb/=ss
 return V,AA,bb
def run(S,h,data):
 V,A,b=data;F,f,Do=eq(S,h,V)
 F=np.array(F,float);f=np.array(f,float);ss=np.maximum(np.max(abs(F),axis=1),abs(f));ss[ss==0]=1
 r=linprog(np.zeros(len(V)),A_ub=A,b_ub=b,A_eq=F/ss[:,None],b_eq=f/ss,bounds=(0,None),method='highs')
 return r.success
if __name__=='__main__':
 R=json.load(open('a49-18-nonzero-vertex-survivors.json'));out={};start=time.monotonic()
 for s,hists in R.items():
  S=int(s);data=setup(S);surv=[]
  for h in hists:
   if run(S,h,data):surv.append(h)
  print(S,'types',len(data[0]),len(hists),'->',len(surv),'seconds',time.monotonic()-start,flush=True);out[s]=surv
 json.dump(out,open('a49-18-nonzero-moment-survivors.json','w'))
