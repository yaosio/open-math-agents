"""Project one-deletion Wu configurations with a 19/31 cut about a six-point circuit."""
import json,itertools,collections,time,functools
A=[0]+json.load(open('wu50.json'));cuts=[]
for u in range(1,1024):
 X=[x for x in A if (u&x).bit_count()%2==0];Y=[x for x in A if (u&x).bit_count()%2]
 if len(X)>len(Y):X,Y=Y,X
 if len(X)in (19,20):cuts.append((u,X,Y))
def cores(X):
 # distinct six-set circuit iff sum0; use triple pairs with equal sum, disjoint
 T=collections.defaultdict(list);R=set()
 for z in itertools.combinations(X,3):
  s=z[0]^z[1]^z[2]
  for w in T[s]:
   if not set(z)&set(w):R.add(tuple(sorted(z+w)))
  T[s].append(z)
 return R
def projmap(u,core):
 a=core[0];B=[];S={0}
 for x in core[1:]:
  x^=a
  if x not in S:B.append(x);S|={v^x for v in S}
 assert len(B)==4
 for x in range(1,1024):
  if x not in S and (u&x).bit_count()%2==0:B.append(x);S|={v^x for v in S}
  if len(B)==9:break
 assert len(B)==9
 f={}
 for i in range(512):
  x=0
  for j,v in enumerate(B):
   if i>>j&1:x^=v
  f[x]=i
 return a,f
out={};nraw=nproj=0;t=time.monotonic()
for u,X,Y in cuts:
 # core is subset of final smaller side; for 20/31 delete a small point not in core.
 for core in cores(X):
  a,f=projmap(u,core)
  small=[f[x^a]for x in X];b=Y[0];large=[f[y^b]for y in Y]
  for z in (range(len(X))if len(X)==20 else range(len(Y))):
   if len(X)==20 and X[z]in core:continue
   B=small[:z]+small[z+1:]if len(X)==20 else small
   T=large[:z]+large[z+1:]if len(X)==19 else large
   C=collections.Counter(x>>4 for x in B);N=collections.Counter(x>>4 for x in T)
   if C[0]!=6:continue
   nraw+=1
   E=tuple(sum(n*N[g^x]for x,n in C.items())-16 for g in range(32))
   if min(E)<0:continue
   # same-side projected unordered pair capacity: every nonzero quotient direction has 16 lifts
   if any(sum(C[x]*C[x^d]+N[x]*N[x^d]for x in range(32))<32 for d in range(1,32)):continue
   nproj+=1
   S=tuple(sorted(x>>4 for x in B if x>>4));n=tuple(N[x]for x in range(32))
   key=(S,n)
   if key not in out:out[key]=(sum(e==0 for e in E),u,core,z,B,T,E)
 print(u,len(X),'raw',nraw,'passed',nproj,'unique',len(out),flush=True)
H=sorted([(z,key[0],key[1],*v)for key,(z,*v)in out.items()],reverse=True)
json.dump(H,open('a50-wu-core6-profiles.json','w'));print('total',nraw,nproj,len(H),'seconds',time.monotonic()-t)
if H:print('max tight cells',H[0][0])
