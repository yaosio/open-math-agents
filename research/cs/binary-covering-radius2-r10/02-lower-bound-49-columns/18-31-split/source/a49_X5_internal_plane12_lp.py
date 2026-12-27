"""Joint Walsh/type histogram and internal pair-multiplicity table, new m_B<=5."""
from a49_nonzero_degree4 import rows,setup
import numpy as np,collections,json,time
from scipy.optimize import linprog
# physical difference tables: mB+mT>=1 and <=10, mB<=5
pairs=[(b,t)for b in range(3)for t in range(11-b)if b+t>=1]
def solve(S,h,base):
 V,A,b,F,f=rows(S,h,base);N=len(V);M=len(pairs)
 A=[r+[0]*M for r in A];F=[r+[0]*M for r in F]
 A.append([0]*N+[int(x==2) for x,y in pairs]);b.append(12)
 # sharpen the bound on m_B(s) to <=5
 A.append([x*x*(x%4==2)for x,y,*_ in V]+[0]*M);b.append(256*(18+4)-18**2)
 E=sum((i+1)**2*c for i,c in enumerate(h));R=(E+46)//4
 # sum B-pair/T-pair counts, and rectangle count
 F.extend([[0]*N+[1]*M,[0]*N+[x for x,y in pairs],[0]*N+[y for x,y in pairs],[0]*N+[x*y for x,y in pairs]])
 f.extend([511,153,465,R])
 F.extend([[x**4 for x,y,*_ in V]+[-2048*x*x for x,y in pairs],[y**4 for x,y,*_ in V]+[-2048*y*y for x,y in pairs]])
 f.extend([512*18**2-18**4,512*31**2-31**4])
 # Polynomial cost and e(B) tied in one exact bound
 A.append([(x*x-4*(x%4==2))*(y-3)*(y+1)+2*x*x*y for x,y,*_ in V]+[0]*M)
 b.append(512*(E-98)+2*18**2*31-2*512*18)
 AA=np.array(A,float);bb=np.array(b,float);FF=np.array(F,float);ff=np.array(f,float)
 sa=np.maximum(abs(AA).max(axis=1),abs(bb));sa[sa==0]=1
 sf=np.maximum(abs(FF).max(axis=1),abs(ff));sf[sf==0]=1
 X=AA/sa[:,None];Y=FF/sf[:,None]
 r=linprog(np.zeros(N+M),A_ub=X,b_ub=bb/sa,A_eq=Y,b_eq=ff/sf,bounds=(0,None),method='highs')
 if r.success:return 'feasible',None
 r=linprog(np.r_[bb/sa,ff/sf,-ff/sf],A_ub=np.vstack([-np.vstack([X,Y,-Y]).T,np.ones(len(A)+2*len(F))]),b_ub=np.r_[np.zeros(N+M),1],bounds=(0,None),method='highs')
 if not r.success or r.fun>=-1e-10:return 'uncertified',None
 x=r.x[:len(A)]/sa;z=(r.x[len(A):len(A)+len(F)]-r.x[len(A)+len(F):])/sf
 for Q in [10**k for k in range(6,19,2)]:
  y=[max(0,int(round(v*Q)))for v in x];w=[int(round(v*Q))for v in z]
  vals=[sum(a[i]*v for a,v in zip(A,y))+sum(a[i]*v for a,v in zip(F,w))for i in range(N+M)]
  # add separately to normalization rows for both Walsh and physical columns.
  w[0]+=max(0,-min(vals[:N]));w[-6]+=max(0,-min(vals[N:]))
  rhs=sum(a*v for a,v in zip(b,y))+sum(a*v for a,v in zip(f,w))
  if rhs<0:return 'certified',[y,w]
 return 'uncertified',None
D=json.load(open('a49-X5-rank3-odd-parity-verified-rem.json'));out={};certs=[]
for S,H in D.items():
 if not H:continue
 data=setup(int(S));st=collections.Counter();rem=[]
 for h in H:
  ok,c=solve(int(S),h,data);st[ok]+=1
  if c:certs.append({'S':int(S),'h':h,'cert':c});print('EXCLUDE',S,h[:4],flush=True)
  else:rem.append(h)
 print(S,len(H),'->',len(rem),st,flush=True);out[S]=rem
 json.dump(certs,open('a49-X5-internal-plane12-certs.json','w'));json.dump(out,open('a49-X5-internal-plane12-rem.json','w'))
