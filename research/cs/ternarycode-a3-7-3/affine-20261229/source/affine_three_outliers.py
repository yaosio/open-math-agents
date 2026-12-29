"""Conditional near-affine 97+3 case. All three outliers share free coordinate after exclusion of 33+outlier and 32+two outliers. Exact candidate 31-word section uses 11+11+9 or 11+10+10 shorter fibers."""
from itertools import product,permutations,combinations
import time
W=list(product(range(3),repeat=5));ix={w:i for i,w in enumerate(W)};N=len(W);d=lambda a,b:sum(x!=y for x,y in zip(a,b));B=[sum(1<<j for j,y in enumerate(W) if d(x,y)<=1) for x in W];adj=[sum(1<<j for j,y in enumerate(W) if d(x,y)>=3) for x in W]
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
assert len(C)==11 and min(d(x,y) for x,y in combinations(C,2))>=3
E={tuple(sorted(tuple(w[i] for i in p) for w in C)) for p in permutations(range(5))};T={s:[w for w in W if sum(w)%3==s] for s in range(3)}
Z10=[]
for line in open('/tmp/a373-zero5-10.txt'):Z10.append([tuple(map(int,x)) for x in line.split()])
L11={};L10={}
for s in range(3):
 L11[s]=sorted({mask([tuple((a+b)%3 for a,b in zip(w,t)) for w in R]) for R in E for t in T[s]});assert len(L11[s])==486
 L10[s]=sorted({mask([((w[0]+s)%3,)+w[1:] for w in R]) for R in Z10});assert len(L10[s])==24300
# Pair compatibility across distinct cosets, cached globally per coset pair.
P11={};P10={}
for a,b in permutations(range(3),2):
 X=L11[a];Y=L11[b];Z=L10[b];Q11=[];Q10=[]
 for i,x in enumerate(X):
  H=forbidden(x)
  for j,y in enumerate(Y):
   if not H&y:Q11.append((x,y,H|forbidden(y)))
  for j,y in enumerate(Z):
   if not H&y:Q10.append((x,y,H|forbidden(y)))
 P11[a,b]=Q11;P10[a,b]=Q10
 print('slices',a,b,'11+11 pairs',len(Q11),'11+10 pairs',len(Q10),flush=True)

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
W6=list(product(range(3),repeat=6));zero=(0,)*6;Z=sorted({tuple(sorted(z)) for z in W6 if sum(z)%3!=1 and d(z,zero)>=3});Q=[]
for z in Z:
 for w in W6:
  if sum(w)%3==1 or d(w,zero)<3 or d(w,z)<3:continue
  if any(z[i]==z[i+1] and w[i]>w[i+1] for i in range(5)):continue
  Q.append((z,w))
assert len(Q)==791;excluded=0;foundn=0
for z,w in Q:
 choices=[]
 for i in range(6):
  pools=[];counts=[]
  for a in range(3):
   P=sum(1<<j for j,u in enumerate(W) if (sum(u)+a)%3==1 and min(d(u[:i]+(a,)+u[i:],v) for v in (zero,z,w))>=3);pools.append(P);counts.append(sum(x&~P==0 for x in L11[(1-a)%3]))
  # best coordinate estimate: any pattern must have an 11-set; prefer few viable 11 options or small total pools.
  choices.append((sum(counts),sum(p.bit_count() for p in pools),i,pools,counts))
 _,_,i,pools,counts=min(choices);found=None;n11=0;n10=0;max9=0;max10=0
 for a,b in combinations(range(3),2):
  c=3-a-b
  if not counts[a] or not counts[b]:continue
  for X,Y,H in P11[(1-a)%3,(1-b)%3]:
   if X&~pools[a] or Y&~pools[b]:continue
   n11+=1;R=pools[c]&~H;max9=max(max9,R.bit_count());take=completion(R,9)
   if take is not None:found=(a,b,c,X,Y,sum(1<<v for v in take));break
  if found:break
 if found is None:
  for a,b in permutations(range(3),2):
   c=3-a-b
   if b>c or not counts[a]:continue # other two labels both10, pick either one
   for X,Y,H in P10[(1-a)%3,(1-b)%3]:
    if X&~pools[a] or Y&~pools[b]:continue
    n10+=1;R=pools[c]&~H;max10=max(max10,R.bit_count());take=completion(R,10)
    if take is not None:found=(a,b,c,X,Y,sum(1<<v for v in take));break
   if found:break
 if found:
  a,b,c,X,Y,Z0=found;S=[W[j][:i]+(v,)+W[j][i:] for v,T0 in ((a,X),(b,Y),(c,Z0)) for j in bits(T0)];assert len(S)==31 and all(sum(u)%3==1 and min(d(u,v) for v in (zero,z,w))>=3 for u in S) and all(d(x,y)>=3 for x,y in combinations(S,2));foundn+=1
  open('/tmp/a373-affine31-'+''.join(map(str,z))+''.join(map(str,w))+'.txt','w').write('\n'.join(''.join(map(str,x)) for x in sorted(S))+'\n')
 else:excluded+=1
 print(''.join(map(str,z)),''.join(map(str,w)),i,counts,'pairs',n11,n10,'max pool',max9,max10,'FOUND' if found else 'EXCLUDED',flush=True)
print('excluded',excluded,'found',foundn,'total',len(Q),flush=True)
