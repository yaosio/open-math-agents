"""Column generation on all 9,941,355 feasible radial profiles.
Pricing enumerates exact integer profiles and exact integer dual residuals
in C++, avoiding a gigantic LP. No code constructed by this relaxation."""
from itertools import product,combinations_with_replacement
from math import comb
from fractions import Fraction
import numpy as np,sys,time,json,subprocess
from scipy.optimize import linprog
from pathlib import Path
F=np.array(list(product(range(3),repeat=7)));s=np.array([comb(7,i)*2**i for i in range(8)],dtype=np.int64)
I=list(range(2,8));E=list(range(3,8));m=105;AE=[];B=[];UE=[];V=[]
z=np.zeros(5,dtype=np.int64)
def eq(x,b):AE.append(x);B.append(b)
def le(x,b):UE.append(x);V.append(b)
for c,n in enumerate((105,1470,612)):eq(z,n)
eq(np.ones(5,dtype=np.int64),5460)
def ballcount(i,k):return (i+1 if k==i else 0)+(2*(8-i) if k==i-1 else 0)+(i+1 if k==i+1 else 0)
for i in I:
 eq(np.array([-2*int(k==i) for k in E]),0)
 eq(np.array([-2*ballcount(i,k) for k in E]),m*ballcount(i,0))
 eq(z,m*s[i])
wt=np.count_nonzero(F,axis=1);pairs=list(combinations_with_replacement(range(6),2))
for a,b in pairs:
 i,j=I[a],I[b];pp=[]
 for k in range(8):
  w=np.array([1]*k+[0]*(7-k));pp.append(np.count_nonzero((wt==i)&(np.count_nonzero(F!=w,axis=1)==j)))
 eq(np.array([-2*pp[k] for k in E]),m*pp[0])
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(k,i):return sum((-1)**j*2**(k-j)*C(i,j)*C(7-i,k-j) for j in range(k+1))
for k in range(1,8):le(np.array([-2*K(k,i) for i in E]),m*K(k,0))
le(np.array([-1,0,0,0,0]),-769)
mode='105-balanced-no-triple'
tables=[];TH=set()
for a,b,c,d in product(range(1,18),repeat=4):
 e=35-a-b;f=35-c-d;g=35-a-c;h=35-b-d;i=35-g-h
 q=(a,b,e,c,d,f,g,h,i)
 if all(1<=x<=17 for x in q):tables.append(sum(x*x for x in q));TH.add(tuple(sorted(q)))
assert tables
for j,mn,mx in [(1,3675,3675),(2,min(tables),max(tables))]:
 row=np.array([2*C(7-d,j) for d in E]);le(row,C(7,j)*(mx-105));le(-row,-C(7,j)*(mn-105))
print('pair tables',len(tables),'min/max squared sum',min(tables),max(tables),flush=True)
# Exact no-full-triple local 3D projection atlas.
F3=np.array(list(product(range(3),repeat=3)));D3=np.count_nonzero(F3[:,None]!=F3[None,:],axis=2);PP={(0,0,0,0),(1,0,0,0),(2,1,0,0),(2,0,1,0),(2,0,0,1)}
for line in open('/tmp/a373-projected-dense3-all-csp.tsv'):
 k,mask,r=map(int,line.split())
 if r!=10 or k>17:continue
 ids=[i for i in range(27) if mask>>i&1];v=D3[np.ix_(ids,ids)][np.triu_indices(k,1)];PP.add((k,*[int(np.count_nonzero(v==j)) for j in (1,2,3)]))
PP=np.array(sorted(PP),dtype=np.int64);TH=np.array(sorted(TH),dtype=np.int64);nf=len(PP)+len(TH);print('atlas profiles',len(PP),'pair hist profiles',len(TH),flush=True)
fixed=np.zeros((len(B),nf),dtype=np.int64)
def add_fixed(e,p,t,b):
 global fixed
 eq(np.array(e,dtype=np.int64),b);fixed=np.vstack((fixed,np.r_[p,t]))
add_fixed(z,np.zeros(len(PP),dtype=int),np.ones(len(TH),dtype=int),21)
add_fixed(z,np.ones(len(PP),dtype=int),np.zeros(len(TH),dtype=int),1890)
for k in range(18):
 add_fixed(z,(PP[:,0]==k).astype(int),-10*np.count_nonzero(TH==k,axis=1),0)
for i,e in enumerate([[-18,0,0,0,0],[-36,-18,0,0,0],[-6,-12,-10,0,0]]):add_fixed(e,PP[:,i+1],np.zeros(len(TH),dtype=int),0)
add_fixed([-C(7-d,2) for d in E],np.zeros(len(PP),dtype=int),np.sum(TH*(TH-1)//2,axis=1),0)
AE=np.array(AE,dtype=np.int64);B=np.array(B,dtype=np.int64);UE=np.array(UE,dtype=np.int64);V=np.array(V,dtype=np.int64);nrow=len(B)
def features(P):
 cat=P[:,0];D=P[:,1:];q=[(cat==k).astype(np.int64) for k in range(3)]+[np.zeros(len(cat),dtype=np.int64)]
 for j in range(6):q.extend([D[:,j]*(cat==0),D[:,j]*(cat<2),D[:,j]])
 for a,b in pairs:q.append(D[:,a]*D[:,b])
 return np.vstack((np.array(q,dtype=np.int64),np.zeros((nrow-len(q),len(cat)),dtype=np.int64)))
def pricecoeff(y):
 lin=[]
 for k in range(3):
  for j in range(6):lin.append((y[4+3*j] if k==0 else 0)+(y[5+3*j] if k<2 else 0)+y[6+3*j])
 return [*y[:3],*lin,*y[22:43]]
p=subprocess.Popen(['/tmp/a373-hole-full-profile-pricer105'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
print(p.stdout.readline().strip(),flush=True)
def send(s):p.stdin.write(s+'\n');p.stdin.flush()
send('S 300');S={}
while True:
 l=p.stdout.readline().strip()
 if l=='END':break
 j,*v=map(int,l.split());S[j]=v
t=time.monotonic();ART=np.column_stack((np.eye(nrow),-np.eye(nrow)))
for idx,sgn in [(0,0),(0,1),(0,-1),(4,1),(4,-1)]:
 c=np.array([sgn*int(i==idx) for i in range(5)])
 for step in range(150):
  P=np.array(list(S.values()),dtype=np.int64);F0=features(P);A0=np.column_stack((AE,fixed,F0,ART));U0=np.column_stack((UE,np.zeros((len(V),nf+len(P)+2*nrow))))
  rc=np.r_[c,np.zeros(nf+len(P)),np.full(2*nrow,1000.)]
  r=linprog(rc,A_ub=U0,b_ub=V,A_eq=A0,b_eq=B,bounds=(0,None),method='highs',options={'time_limit':10})
  if not r.success:print('LP fail',r.status,r.message);break
  y=r.eqlin.marginals
  send('D 128 '+' '.join(map(str,pricecoeff(y))))
  count=int(p.stdout.readline().split()[1]);best=0;new=0
  for _ in range(count):
   l=p.stdout.readline().split();v=float(l[0]);j=int(l[1]);best=max(best,v)
   if j not in S and v>1e-7:S[j]=list(map(int,l[2:]));new+=1
  assert p.stdout.readline().strip()=='END'
  arts=r.x[5+nf+len(P):].sum()
  if step%5==0:print('objective',E[idx],sgn,'step',step,'cols',len(S),'best',best,'art',arts,'elapsed',time.monotonic()-t,flush=True)
  if best<=1e-7:
   
   scale=10**8;y=np.rint(y*scale).astype(np.int64);v=np.minimum(0,np.rint(r.ineqlin.marginals*scale)).astype(np.int64)
   send('I '+' '.join(map(str,pricecoeff(y))));line=p.stdout.readline().split();assert line[0]=='MAX'
   shifts=[max(0,int(x)) for x in line[1:]]
   for k in range(3):y[k]-=shifts[k]
   fx=y@fixed;shiftp=max(0,int(np.max(fx[:len(PP)])));shiftt=max(0,int(np.max(fx[len(PP):])));y[43]-=shiftt;y[44]-=shiftp;assert np.all(y@fixed<=0)
   coeff=y@AE+v@UE;delta=max(0,int(np.max(coeff-c*scale)));y[3]-=delta;assert np.all(y@AE+v@UE<=c*scale)
   send('I '+' '.join(map(str,pricecoeff(y))));line=p.stdout.readline().split();assert all(int(x)<=0 for x in line[1:])
   lb=Fraction(int(y@B+v@V),scale)
   print('RESULT',E[idx],sgn,'art',arts,'opt',r.fun,'exact',str(lb),float(lb),'cols',len(S),'elapsed',time.monotonic()-t,flush=True)
   Path(f'/tmp/a373-hole-full-profile-{mode}-dual-{idx}-{sgn}.json').write_text(json.dumps(dict(y=y.tolist(),v=v.tolist(),scale=scale,objective=idx,sign=sgn,bound=str(lb))))
   if sgn==0 and lb>0:print('INFEASIBLE exact dual despite zero original objective',flush=True);send('Q');p.wait();sys.exit(0)
   break
  if new==0:print('no new columns, numerical tolerance',best);break
 else:print('CAP',idx,sgn)
send('Q');p.wait()
