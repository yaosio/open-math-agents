"""Exploratory only: learn a rank-conditioned vertex potential from
actual certificate states. No theorem or unrestricted lower bound is
claimed unless the learned adversary is independently proved."""
import collections,gzip,json,random,time,numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
from projection_bound import below,bits,add,solved
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
N=16;K=8
# Definitely eliminated keys and the uniquely certified pivot receive 0.
keys=[(a,b)for a in range(K)for b in range(N-K+1)if (a,b)!=(K-1,N-K)]
ix={p:j for j,p in enumerate(keys)};D=len(keys)
def feat(P):
 B=below(P);v=np.zeros(D,dtype=np.int8)
 for p,q in zip(P,B):
  j=ix.get((q.bit_count(),p.bit_count()))
  if j is not None:v[j]+=1
 return v
states=[]
for mode,obj in stream_items('root-regrouped-weighted.json.gz'):
 if mode=='node':
  _,_,r=obj
  if len(r['P'])==N and r['k']==K:states.append(tuple(r['P']))
rnd=random.Random(20261224)
sample=[(0,)*N]+rnd.sample(states,min(220,len(states)))
# Additional near-solved total-order partial states, where classical
# adversary potential often fails; use random legal comparisons.
for _ in range(100):
 P=(0,)*N;perm=list(range(N));rnd.shuffle(perm);pos={i:j for j,i in enumerate(perm)}
 for __ in range(rnd.randint(15,38)):
  B=below(P);pairs=[(i,j)for i in range(N)for j in range(i+1,N)if not((P[i]|B[i])>>j&1)]
  if not pairs:break
  i,j=rnd.choice(pairs);P=add(P,i,j)if pos[i]<pos[j]else add(P,j,i)
 sample.append(P)
def cases(P):
 B=below(P);cls=[(P[i],B[i])for i in range(N)];seen=set()
 for i in range(N):
  for j in range(i+1,N):
   if (P[i]|B[i])>>j&1:continue
   z=tuple(sorted((cls[i],cls[j])))
   if z in seen:continue
   seen.add(z);yield i,j
def constraints(P):
 x=feat(P)
 for i,j in cases(P):
  a=tuple((x-feat(add(P,i,j))).tolist());b=tuple((x-feat(add(P,j,i))).tolist())
  yield tuple(sorted((a,b)))
C=set()
for P in sample:C.update(constraints(P))
print('sample',len(sample),'unique disjunctions',len(C),'features',D,flush=True)
# Solve a coarse finite relaxation; proof requires separate validation.
rows=[];cols=[];vals=[];rhs=[];bs=0
for a,b in sorted(C):
 for v in (a,b)if a!=b else (a,):
  row=len(rhs)
  for j,x in enumerate(v):
   if x:rows.append(row);cols.append(j);vals.append(x)
  if a!=b:
   rows.append(row);cols.append(D+bs);vals.append(-64 if v==a else 64)
  rhs.append(65 if a!=b and v==b else 1)
 if a!=b:bs+=1
mat=coo_matrix((vals,(rows,cols)),shape=(len(rhs),D+bs)).tocsc()
obj=np.zeros(D+bs);obj[ix[0,0]]=-N
integr=np.zeros(D+bs);integr[D:]=1
t=time.monotonic()
r=milp(obj,integrality=integr,bounds=Bounds(np.zeros(D+bs),np.r_[np.full(D,3.0),np.ones(bs)]),constraints=LinearConstraint(mat,np.full(len(rhs),-np.inf),np.array(rhs)),options={'time_limit':45,'mip_rel_gap':0.015})
print('status',r.message,'objective',None if r.fun is None else -r.fun,'seconds',time.monotonic()-t,flush=True)
if r.x is not None:
 w=r.x[:D];print('weights',[(k,round(x,4))for k,x in zip(keys,w)if x>1e-6],flush=True)
 bad=0;worst=0;ex=None
 for P in states:
  v=feat(P)@w
  for i,j in cases(P):
   drop=v-max(feat(add(P,i,j))@w,feat(add(P,j,i))@w)
   if drop>1+1e-7:bad+=1
   if drop>worst:worst=drop;ex=(P,i,j)
 print('all certificate states violations',bad,'max drop',worst,'example',ex,flush=True)
