"""Four outliers: exact compatible 30-word section in full-support sum=1 hyperplane of length6.
Uses indexed catalogs of all zero-sum5 10/11 codes. 30-section distributions: 10/10/10,11/10/9,11/11/8.
"""
from itertools import product,permutations,combinations
from functools import lru_cache
import time
W=list(product(range(3),repeat=5));N=len(W);ix={w:i for i,w in enumerate(W)};d=lambda a,b:sum(x!=y for x,y in zip(a,b));B=[sum(1<<j for j,y in enumerate(W) if d(x,y)<=1) for x in W];adj=[sum(1<<j for j,y in enumerate(W) if d(x,y)>=3) for x in W]
def bits(z):
 while z:
  w=z&-z;z-=w;yield w.bit_length()-1

def mask(R):return sum(1<<ix[w] for w in R)
def forbidden(x):
 b=0
 for j in bits(x):b|=B[j]
 return b
C={(0,)*5}
for p in ((0,1,2,2,1),(0,2,1,1,2)):
 for j in range(5):C.add(p[j:]+p[:j])
assert len(C)==11 and min(d(a,b) for a,b in combinations(C,2))>=3
E={tuple(sorted(tuple(w[i] for i in p) for w in C)) for p in permutations(range(5))};T={s:[w for w in W if sum(w)%3==s] for s in range(3)};L={};Z10=[[tuple(map(int,x)) for x in l.split()] for l in open('/tmp/a373-zero5-10.txt')]
for s in range(3):
 L[s,11]=sorted({mask([tuple((a+b)%3 for a,b in zip(w,t)) for w in R]) for R in E for t in T[s]});assert len(L[s,11])==486
 L[s,10]=sorted({mask([((w[0]+s)%3,)+w[1:] for w in R]) for R in Z10});assert len(L[s,10])==24300
F={};U={};CM={}
for key,L0 in L.items():
 s,k=key;codes=[0]*N
 for j,x in enumerate(L0):
  for v in bits(x):codes[v]|=1<<j
 F[key]=codes;U[key]=(1<<len(L0))-1
# All target-eligible words forbidden by a pair are already represented in F. Use bitsets over 24,300 codes.
H={key:[forbidden(x) for x in L0] for key,L0 in L.items()}; masks={s:sum(1<<ix[w] for w in T[s]) for s in range(3)}
for a,b in permutations(range(3),2):
 for k,h in ((11,11),(11,10),(10,10)):
  if k==h and a>b:continue
  nr=0;out=[];F0=F[b,h]
  for z in H[a,k]:
   invalid=0
   for v in bits(z&masks[b]):invalid|=F0[v]
   q=U[b,h]&~invalid;out.append(q);nr+=q.bit_count()
  CM[a,k,b,h]=out;print('compatibility index',a,k,b,h,'pairs',nr,flush=True)

def compatible_pairs(a,k,b,h,LA,LB):
 # use precomputed orientation (11 before10, otherwise sorted cosets)
 rev=False
 if k<h or (k==h and a>b): a,b,k,h,LA,LB=b,a,h,k,LB,LA;rev=True
 M=CM[a,k,b,h]
 for i in bits(LA):
  for j in bits(M[i]&LB):
   if rev:yield j,i
   else:yield i,j

@lru_cache(maxsize=12000)
def allowed_codes(s,k,P):
 invalid=0
 for v in bits(masks[s]&~P):invalid|=F[s,k][v]
 return U[s,k]&~invalid

def completion(P,k):
 if k==0:return []
 if P.bit_count()<k:return None
 o=[];cs=[];q=P;nb=0
 while q:
  nb+=1;r=q
  while r:
   x=r&-r;v=x.bit_length()-1;r-=x;q-=x;r&=~adj[v];o.append(v);cs.append(nb)
 for v,c in reversed(list(zip(o,cs))):
  if c<k:return None
  R=completion(P&adj[v],k-1)
  if R is not None:return [v]+R
  P&=~(1<<v)
 return None
# Precompute for each possible outlier the 243-bit mask of safe inside-H1 words.
W6=[w for w in product(range(3),repeat=6) if sum(w)%3==1];outer=[w for w in product(range(3),repeat=6) if sum(w)%3!=1];safe={w:sum(1<<j for j,x in enumerate(W6) if d(x,w)>=3) for w in outer};zero=(0,)*6
# Fiber projection maps: for an inside word, the coordinate's symbol and suffix index.
sections=[[(x[i],ix[x[:i]+x[i+1:]]) for x in W6] for i in range(6)]
R=[tuple(tuple(map(int,x)) for x in l.split()) for l in open('/tmp/a373-four-outlier-profiles.txt')];assert len(R)==5201
foundn=0;excluded=0;start=time.monotonic();types=[(10,10,10),(11,10,9),(11,11,8)]
for case,vs in enumerate(R,1):
 outs=(zero,)+vs;P=safe[zero]
 for x in vs:P&=safe[x]
 options=[]
 for i in range(6):
  pools=[0]*3
  for j in bits(P):a,v=sections[i][j];pools[(1-a)%3]|=1<<v
  best={}
  AL={(s,k):allowed_codes(s,k,pools[s]) for s in range(3) for k in (10,11)}
  # Evaluate cheap upper proxy on all six label assignments. Keep coordinate minimizing per distribution.
  S10=[AL[s,10].bit_count() for s in range(3)];S11=[AL[s,11].bit_count() for s in range(3)];
  est0=min(S10[0]*S10[1],S10[0]*S10[2],S10[1]*S10[2]) if min(S10)>0 else 0
  est1=sum(S11[a]*S10[b] for a,b in permutations(range(3),2) if pools[3-a-b].bit_count()>=9)
  est2=sum(S11[a]*S11[b] for a,b in combinations(range(3),2) if pools[3-a-b].bit_count()>=8)
  options.append(((est0,est1,est2),i,pools,AL))
 found=None;tests=[0,0,0];raw=[0,0,0]
 for typ in range(3):
  est,i,pools,AL=min(options,key=lambda x:x[0][typ]);raw[typ]=est[typ]
  if not est[typ]:continue
  if typ==0:
   # All cosets must select a size10 code; intersect two stored compatibility masks for final coset.
   for a in bits(AL[0,10]):
    P2=CM[0,10,2,10][a]&AL[2,10]
    if not P2:continue
    for b in bits(CM[0,10,1,10][a]&AL[1,10]):
     tests[0]+=1;Q=P2&CM[1,10,2,10][b]
     if Q:found=(i,(0,1,2),(L[0,10][a],L[1,10][b],L[2,10][next(bits(Q))]));break
    if found:break
  else:
   k,h,l=types[typ];order=permutations(range(3),2) if typ==1 else combinations(range(3),2)
   for a,b in order:
    c=3-a-b
    if pools[c].bit_count()<l:continue
    for x,y in compatible_pairs(a,k,b,h,AL[a,k],AL[b,h]):
     tests[typ]+=1;X=L[a,k][x];Y=L[b,h][y];R0=pools[c]&~(H[a,k][x]|H[b,h][y]);Z0=completion(R0,l)
     if Z0 is not None:found=(i,(a,b,c),(X,Y,sum(1<<v for v in Z0)));break
    if found:break
  if found:break
 if found:
  i,cs,M=found;S=[W[j][:i]+((1-s)%3,)+W[j][i:] for s,x in zip(cs,M) for j in bits(x)];assert len(S)==30 and all(sum(u)%3==1 and min(d(u,v) for v in outs)>=3 for u in S) and all(d(x,y)>=3 for x,y in combinations(S,2));foundn+=1
  if foundn<=10:open('/tmp/a373-affine30-'+str(case)+'.txt','w').write('\n'.join(''.join(map(str,x)) for x in sorted(S+list(outs)))+'\n')
 else:excluded+=1
 print(case,' '.join(''.join(map(str,x)) for x in vs),'raw',raw,'tests',tests,'FOUND' if found else 'EXCLUDED',flush=True)
 if case%100==0:print('PROGRESS',case,'excluded',excluded,'found',foundn,'seconds',round(time.monotonic()-start,2),flush=True)
print('TOTAL',excluded,foundn,'cache',allowed_codes.cache_info(),flush=True)
