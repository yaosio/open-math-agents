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

data=json.load(open('/tmp/a373-hole-full-profile-100-lyons-hist-no-triple-pairtypes-dual-0-1.json'));y=np.array(data['y'],dtype=np.int64);v=np.array(data['v'],dtype=np.int64);scale=data['scale'];lb=Fraction(data['bound']);scores=fixed_prices(y)
assert all(np.max(q)<=0 for q in scores)

TARGET=770;gap=int((Fraction(TARGET)-lb)*scale)
cc,tc,ac=[-q for q in scores]
# Any chosen pair table contributes ten copies of each of its nine cell
# sizes to the local atlas. Lower bound the reduced cost of all these
# columns by the best allowed atlas per size, then minimize per type pair.
amin=np.full(19,10**18,dtype=np.int64)
for j,v in zip(PP[:,0],ac):amin[j]=min(amin[j],v)
loss=tc+10*np.sum(amin[TH[:,2:]],axis=1)
pm=np.full(55,10**18,dtype=np.int64)
np.minimum.at(pm,TPI,loss)
# all pair types ought to have some table and atlas support
assert np.all(pm<10**17)
lower=cc+TPZ@pm
keep=np.flatnonzero(lower<=gap)
print('target E3',TARGET,'exact dual gap units',gap,'combo only',np.count_nonzero(cc<=gap),'after required pair types and atlas size lower bounds',len(keep))
print('minimal combined reduced-cost units',int(lower.min()))
print('remaining combo type counts',Z[keep].tolist())
json.dump(dict(indices=keep.tolist(),type_counts=Z[keep].tolist(),gap=gap,lower=lower[keep].tolist()),open('/tmp/a373-e3-770-combo-pair-atlas-filter.json','w'))

# Exact radial cost minima by category and total distance across ALL profiles.
p=subprocess.Popen(['/tmp/a373-hole-full-profile-pricer-hist-cost'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
print(p.stdout.readline().strip())
p.stdin.write('T '+' '.join(map(str,pricecoeff(y)))+'\n');p.stdin.flush()
q=p.stdout.readline().split();assert q[0]=='TMAX';mx=np.array(list(map(int,q[1:])),dtype=np.int64).reshape(3,50);p.stdin.write('Q\n');p.stdin.flush();p.wait()
assert np.all(mx<=0)
# Successive shortest path with exact integer arithmetic. Verify optimum
# using no negative cycle in final residual graph (Bellman-Ford all roots).
def transport(D,cost):
 n=55;src=53;sink=54;G=[[] for _ in range(n)]
 def edge(a,b,cap,c):
  G[a].append([b,cap,c,len(G[b])]);G[b].append([a,0,-c,len(G[a])-1])
 for c,m in enumerate((100,1400,687)):edge(src,c,m,0)
 for i,h in enumerate(D):
  edge(3+i,sink,int(h),0)
  for c in range(3):
   if cost[c,i]!=(1<<63)-1:edge(c,3+i,int(h),int(cost[c,i]))
 total=0;flow=0
 while flow<2187:
  d=[10**30]*n;pr=[None]*n;d[src]=0
  for _ in range(n-1):
   changed=False
   for i in range(n):
    if d[i]>=10**30:continue
    for k,(j,cap,c,rev) in enumerate(G[i]):
     if cap and d[j]>d[i]+c:d[j]=d[i]+c;pr[j]=(i,k);changed=True
   if not changed:break
  if pr[sink] is None:return None
  aug=2187-flow;j=sink
  while j!=src:
   i,k=pr[j];aug=min(aug,G[i][k][1]);j=i
  j=sink
  while j!=src:
   i,k=pr[j];v,cap,c,rev=G[i][k];assert v==j;G[i][k][1]-=aug;G[j][rev][1]+=aug;j=i
  total+=aug*d[sink];flow+=aug
 # exact residual no negative-cycle check, certificate for minimum.
 d=[0]*n
 for t in range(n):
  changed=False
  for i in range(n):
   for j,cap,c,rev in G[i]:
    if cap and d[j]>d[i]+c:d[j]=d[i]+c;changed=True
  if not changed:break
 assert not changed
 return total
cost=np.where(mx==np.iinfo(np.int64).min,np.iinfo(np.int64).max,-mx)
remain=[]
for i in keep:
 r=transport(H[i],cost)
 v=None if r is None else int(lower[i])+r
 print('combo',Z[i].tolist(),'fixed minimum',int(lower[i]),'radial minimum',r,'combined lower',v,'gap',gap,'survives',v is not None and v<=gap,flush=True)
 if v is not None and v<=gap:remain.append(int(i))
print('remaining after radial transport',len(remain),flush=True)
json.dump(dict(remaining=remain,counts=Z[remain].tolist(),max_scores=mx.tolist()),open('/tmp/a373-e3-770-radial-filter.json','w'))
