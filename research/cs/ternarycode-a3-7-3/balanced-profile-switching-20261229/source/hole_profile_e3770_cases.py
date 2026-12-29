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
I=list(range(2,8));E=list(range(3,8));m=100;AE=[];B=[];UE=[];V=[]
z=np.zeros(5,dtype=np.int64)
def eq(x,b):AE.append(x);B.append(b)
def le(x,b):UE.append(x);V.append(b)
for c,n in enumerate((100,1400,687)):eq(z,n)
eq(np.ones(5,dtype=np.int64),4950)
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
mode='100-lyons-hist-no-triple-pairtypes'
R=json.load(open('/tmp/a373-lyons-marginal-tables.json'));M1=[sum(a*a for a in r) for r in R['types']]
for j,mn,mx in [(1,min(M1),max(M1)),(2,R['min'],R['max'])]:
 row=np.array([2*C(7-d,j) for d in E]);le(row,C(7,j)*(mx-100));le(-row,-C(7,j)*(mn-100))
types=R['types'];H=[];Z=[]
for q in combinations_with_replacement(range(len(types)),7):
 p={0:1}
 for j in q:
  z0={}
  for k,v in p.items():
   for a in types[j]:z0[k+100-a]=z0.get(k+100-a,0)+v
  p=z0
 H.append(tuple(p.get(i,0) for i in range(441,491)));Z.append(tuple(q.count(j) for j in range(10)))
H=np.array(H,dtype=np.int64);Z=np.array(Z,dtype=np.int64)
eq(z,1) # row43 combo mass
for i in range(50):eq(z,0) # rows44..93 histogram
TH=np.array(json.load(open('/tmp/a373-lyons-pair-histograms.json'))['histograms'],dtype=np.int64)
F3=np.array(list(product(range(3),repeat=3)));D3=np.count_nonzero(F3[:,None]!=F3[None,:],axis=2);PP={(0,0,0,0),(1,0,0,0),(2,1,0,0),(2,0,1,0),(2,0,0,1)}
for line in open('/tmp/a373-projected-dense3-all-csp.tsv'):
 k,mask,r=map(int,line.split())
 if r!=10:continue
 ids=[i for i in range(27) if mask>>i&1];v=D3[np.ix_(ids,ids)][np.triu_indices(k,1)];PP.add((k,*[int(np.count_nonzero(v==j)) for j in (1,2,3)]))
PP=np.array(sorted(PP),dtype=np.int64);NT=len(TH);NH=len(H);NP=len(PP)
eq(z,21);eq(z,1890) # 94,95
for i in range(10):eq(z,0) # 96..105 marginal types
for i in range(19):eq(z,0) # 106..124 cell sizes
for e in ([-18,0,0,0,0],[-36,-18,0,0,0],[-6,-12,-10,0,0]):eq(np.array(e),0) #125..127
eq(np.array([-C(7-d,2) for d in E]),0) #128 pair moment
CH=np.sum(TH[:,2:]*(TH[:,2:]-1)//2,axis=1)
# Exact pair-type multiplicities follow the SAME seven-coordinate type multiset:
# count(i,j)=z_i*z_j off diagonal, choose(z_i,2) on diagonal.
TP=list(combinations_with_replacement(range(10),2));TI={q:i for i,q in enumerate(TP)}
TPZ=np.array([Z[:,i]*Z[:,j] if i!=j else Z[:,i]*(Z[:,i]-1)//2 for i,j in TP],dtype=np.int64).T
TPI=np.array([TI[tuple(q)] for q in TH[:,:2]],dtype=np.int64)
for i in TP:eq(z,0)

print('histograms',NH,'typed pair histograms',NT,'atlas profiles',NP,flush=True)
def fixed_features(k,ids):
 q=np.zeros((184,len(ids)),dtype=np.int64);ids=np.array(ids,dtype=int)
 if k==0:q[43]=1;q[44:94]=-H[ids].T;q[96:106]=-6*Z[ids].T;q[129:184]=-TPZ[ids].T
 if k==1:
  q[94]=1
  for j in range(10):q[96+j]=(TH[ids,0]==j).astype(int)+(TH[ids,1]==j).astype(int)
  for j in range(19):q[106+j]=-10*np.count_nonzero(TH[ids,2:]==j,axis=1)
  q[128]=CH[ids];q[129+TPI[ids],np.arange(len(ids))]=1
 if k==2:
  q[95]=1
  for j in range(19):q[106+j]=(PP[ids,0]==j)
  q[125:128]=PP[ids,1:4].T
 return q
def fixed_prices(y):
 a=y[43]-H@y[44:94]-6*Z@y[96:106]-TPZ@y[129:184]
 b=y[94]+y[96+TH[:,0]]+y[96+TH[:,1]]-10*np.sum(y[106+TH[:,2:]],axis=1)+y[128]*CH+y[129+TPI]
 c=y[95]+y[106+PP[:,0]]+PP[:,1:4]@y[125:128]
 return [a,b,c]
AE=np.array(AE,dtype=np.int64);B=np.array(B,dtype=np.int64);UE=np.array(UE,dtype=np.int64);V=np.array(V,dtype=np.int64);nrow=len(B)
def features(P):
 cat=P[:,0];D=P[:,1:];q=[(cat==k).astype(np.int64) for k in range(3)]+[np.zeros(len(cat),dtype=np.int64)]
 for j in range(6):q.extend([D[:,j]*(cat==0),D[:,j]*(cat<2),D[:,j]])
 for a,b in pairs:q.append(D[:,a]*D[:,b])
 t=(cat==1).astype(np.int64)+D@np.arange(2,8)
 assert np.all((t>=441)&(t<=490))
 q.append(np.zeros(len(cat),dtype=np.int64))
 for i in range(441,491):q.append((t==i).astype(np.int64))
 return np.vstack((np.array(q,dtype=np.int64),np.zeros((nrow-len(q),len(cat)),dtype=np.int64)))
def pricecoeff(y):
 lin=[]
 for k in range(3):
  for j in range(6):lin.append((y[4+3*j] if k==0 else 0)+(y[5+3*j] if k<2 else 0)+y[6+3*j])
 return [*y[:3],*lin,*y[22:43],*y[44:94]]

old=json.load(open('/tmp/a373-hole-full-profile-100-lyons-hist-no-triple-pairtypes-dual-0-1.json'));oldy=np.array(old['y'],dtype=np.int64);oldv=np.array(old['v'],dtype=np.int64);gap=int((Fraction(770)-Fraction(old['bound']))*old['scale']);scores=fixed_prices(oldy)
R=json.load(open('/tmp/a373-e3-770-radial-filter.json'))['remaining'];print('fixed combo cases',len(R),'gap',gap,flush=True)
AT=np.flatnonzero(-scores[2]<=gap);PT=np.flatnonzero(-scores[1]<=gap)
# Add exact E3=770 equality. Fixed combo column subtracted from RHS.
AE=np.vstack((AE,np.array([1,0,0,0,0])));B=np.r_[B,770];nrow=len(B)
p=subprocess.Popen(['/tmp/a373-hole-full-profile-pricer770'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);print(p.stdout.readline().strip(),flush=True)
def send(s):p.stdin.write(s+'\n');p.stdin.flush()
send('S 300');S={}
while True:
 l=p.stdout.readline().strip()
 if l=='END':break
 j,*v=map(int,l.split());S[j]=v
t=time.monotonic();ART=np.column_stack((np.eye(nrow),-np.eye(nrow)))
for combo in R:
 B0=B-np.r_[fixed_features(0,[combo])[:,0],0]
 # Drop pair columns for types not present in this exact combo.
 J=PT[TPZ[combo,TPI[PT]]>0]
 fixed=np.vstack((np.column_stack((fixed_features(1,J),fixed_features(2,AT))),np.zeros((1,len(J)+len(AT)),dtype=np.int64)));nf=fixed.shape[1]
 c=np.zeros(5)
 for step in range(200):
  P=np.array(list(S.values()),dtype=np.int64);F0=features(P);A0=np.column_stack((AE,fixed,F0,ART));U0=np.column_stack((UE,np.zeros((len(V),nf+len(P)+2*nrow))))
  rc=np.r_[c,np.zeros(nf+len(P)),np.full(2*nrow,1000.)]
  r=linprog(rc,A_ub=U0,b_ub=V,A_eq=A0,b_eq=B0,bounds=(0,None),method='highs',options={'time_limit':20})
  if not r.success:print('LP fail',combo,r.status,r.message,flush=True);break
  y=r.eqlin.marginals;send('D 128 '+' '.join(map(str,pricecoeff(y))))
  count=int(p.stdout.readline().split()[1]);best=0;new=0
  for _ in range(count):
   l=p.stdout.readline().split();v=float(l[0]);j=int(l[1]);best=max(best,v)
   if j not in S and v>1e-7:S[j]=list(map(int,l[2:]));new+=1
  assert p.stdout.readline().strip()=='END'
  arts=r.x[5+nf+len(P):].sum()
  if step%5==0:print('combo',combo,'step',step,'radial',len(S),'fixed',nf,'best',best,'art',arts,'elapsed',time.monotonic()-t,flush=True)
  if best<=1e-7:
   scale=10**8;y=np.rint(y*scale).astype(np.int64);v=np.minimum(0,np.rint(r.ineqlin.marginals*scale)).astype(np.int64)
   send('I '+' '.join(map(str,pricecoeff(y))));l=p.stdout.readline().split();assert l[0]=='MAX'
   for k,x in enumerate(l[1:]):y[k]-=max(0,int(x))
   fx=y@fixed
   y[94]-=max(0,int(fx[:len(J)].max())) if len(J) else 0
   y[95]-=max(0,int(fx[len(J):].max())) if len(AT) else 0
   assert np.all(y@fixed<=0)
   coeff=y@AE+v@UE;delta=max(0,int(np.max(coeff)));y[3]-=delta;assert np.all(y@AE+v@UE<=0)
   send('I '+' '.join(map(str,pricecoeff(y))));l=p.stdout.readline().split();assert all(int(x)<=0 for x in l[1:])
   lb=Fraction(int(y@B0+v@V),scale);print('CASE',combo,Z[combo].tolist(),'art',arts,'exact dual',str(lb),float(lb),'INFEASIBLE' if lb>0 else 'UNRESOLVED','elapsed',time.monotonic()-t,flush=True)
   Path(f'/tmp/a373-e3-770-combo-{combo}-dual.json').write_text(json.dumps(dict(y=y.tolist(),v=v.tolist(),scale=scale,combo=int(combo),bound=str(lb))))
   break
  if new==0:print('no new columns',combo);break
 else:print('CAP',combo)
send('Q');p.wait()
