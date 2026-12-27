"""Exact rational LP bound tightening. Every added integer cut has a verified dual multipler.
No infeasibility inferred from numerical solver alone. Pivot to proof tree only if necessary.
"""
import sys,json,collections,time,itertools,numpy as np
from scipy.optimize import linprog
def setup(k,a):
 n=1<<k;need=512//n;U=7 if k==5 else 5;C=collections.Counter(a)
 A=[];b=[]
 for i in range(n):
  r=[0]*n;r[i]=1;A.append(r);b.append(0 if i==0 else U)
 for i in range(n):
  r=[8*int(i==j)+C[i^j]for j in range(n)]
  A.append([-x for x in r]);b.append(-need);A.append(r);b.append(need+46)
 for u in range(1,n):
  w=sum((v&u).bit_count()%2 for v in a);lim=13-abs(18-2*w)
  r=[(u&j).bit_count()%2 for j in range(n)];A.extend([r,[-x for x in r]]);b.extend([(31+lim)//2,-((31-lim+1)//2)])
 F=[[1]*n];f=[31]
 return A,b,F,f
def cert_max(A,b,F,f,c):
 N=len(c);A1=np.array(A,float);b1=np.array(b,float);F1=np.array(F,float);f1=np.array(f,float)
 r=linprog(-np.array(c,float),A_ub=A1,b_ub=b1,A_eq=F1,b_eq=f1,bounds=(0,None),method='highs')
 if not r.success:return None,r.status
 # Exact rational upper bound dual.
 w=-r.ineqlin.marginals;z=-r.eqlin.marginals
 for M in [1000,100000,10000000,1000000000]:
  y=[max(0,int(round(x*M)))for x in w];v=[int(round(x*M))for x in z]
  vals=[sum(a[i]*t for a,t in zip(A,y))+sum(a[i]*t for a,t in zip(F,v))for i in range(N)]
  for i in range(N):y[i]+=max(0,c[i]*M-vals[i]) # unit upper-bound rows
  rhs=sum(a*t for a,t in zip(b,y))+sum(a*t for a,t in zip(f,v))
  upper=rhs//M
  if upper < int(np.floor(-r.fun+1e-6))+1:return (upper,M,y,v),0
 return None,0
def infeas(A,b,F,f):
 AA=np.asarray(A,float);bb=np.asarray(b,float);FF=np.asarray(F,float);ff=np.asarray(f,float);N=len(A[0])
 sa=np.maximum(abs(AA).max(axis=1),abs(bb));sa[sa==0]=1
 sf=np.maximum(abs(FF).max(axis=1),abs(ff));sf[sf==0]=1
 X=AA/sa[:,None];Y=FF/sf[:,None]
 r=linprog(np.r_[bb/sa,ff/sf,-ff/sf],A_ub=np.vstack([-np.vstack([X,Y,-Y]).T,np.ones(len(A)+2*len(F))]),b_ub=np.r_[np.zeros(N),1],bounds=(0,None),method='highs')
 if not r.success or r.fun>=-1e-10:return None
 x=r.x[:len(A)]/sa;z=(r.x[len(A):len(A)+len(F)]-r.x[len(A)+len(F):])/sf
 for M in [10**k for k in range(6,19,2)]:
  y=[max(0,int(round(v*M)))for v in x];w=[int(round(v*M))for v in z]
  vals=[sum(a[i]*v for a,v in zip(A,y))+sum(a[i]*v for a,v in zip(F,w))for i in range(N)]
  for i in range(N):y[i]+=max(0,-vals[i])
  rhs=sum(a*v for a,v in zip(b,y))+sum(a*v for a,v in zip(f,w))
  if rhs<0:return [y,w]
 return None
def verify_cut(A,b,F,f,c,cert):
 upper,M,y,v=cert
 assert M>=1 and len(y)==len(A)and len(v)==len(F)and all(x>=0 for x in y)
 assert all(sum(a[i]*t for a,t in zip(A,y))+sum(a[i]*t for a,t in zip(F,v))>=M*c[i] for i in range(len(c)))
 assert (sum(a*t for a,t in zip(b,y))+sum(a*t for a,t in zip(f,v)))//M==upper
def solve(k,a,rounds=3):
 A,b,F,f=setup(k,a);n=1<<k;proof=[];seen={tuple(row):rhs for row,rhs in zip(A,b)}
 # deterministic directions: unit upper/lower, sums over singleton neighborhood of empty origin,
 # and pair sums/differences involving any of its neighbors. 
 dirs=[]
 for i in range(1,n):
  r=[0]*n;r[i]=1;dirs.extend([r,[-x for x in r]])
 for i in range(n):
  r=[int(j in {i^v for v in a})for j in range(n)];dirs.extend([r,[-x for x in r]])
 for i,j in itertools.combinations(range(1,n),2):
  r=[int(v in (i,j))for v in range(n)];d=[int(v==i)-int(v==j)for v in range(n)];dirs.extend([r,[-x for x in r],d,[-x for x in d]])
 # Reoptimize original coverage and Fourier constraints, arising from exact integral subset sums.
 dirs=dirs[:2*(n-1)]+[list(r)for r in A[n:]]+dirs[2*(n-1):]
 for turn in range(rounds):
  nc=0
  for c in dirs:
   cert,status=cert_max(A,b,F,f,c)
   if status==2:
    w=infeas(A,b,F,f)
    return ('certified' if w else 'uncertified'),proof,w
   if cert is None:continue
   upper=cert[0]
   if upper>=seen.get(tuple(c),999):continue
   ub=0
   for i,x in enumerate(c):
    if x>0:ub+=x*seen.get(tuple(int(j==i)for j in range(n)),7 if k==5 else 5)
    if x<0:ub+=(-x)*seen.get(tuple(-int(j==i)for j in range(n)),0)
   if upper>=ub:continue
   # Only meaningful if integer upper tightens exact bound implied by existing trivial coordinate bounds.
   if tuple(c)not in seen and upper>=sum(5*max(0,x)for x in c) and k==6:continue
   if tuple(c)not in seen and upper>=sum(7*max(0,x)for x in c) and k==5:continue
   verify_cut(A,b,F,f,c,cert);proof.append([c,cert]);A.append(c);b.append(upper);seen[tuple(c)]=upper;nc+=1
  if not nc:break
 return 'open',proof,None
if __name__=='__main__':
 k=int(sys.argv[1]);R=json.load(open(f'a49-B18-m4-k{k}-dual-orbits.json'))
 for i in map(int,sys.argv[2:]):
  t=time.monotonic();ok,p,c=solve(k,R[i]);print(i,ok,'cuts',len(p),'sec',round(time.monotonic()-t,2),flush=True)
  if ok=='certified':json.dump({'k':k,'orbit':i,'cuts':p,'final':c},open(f'a49-B18-m4-k{k}-orbit{i}-cut-certified.json','w'))
