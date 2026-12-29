"""Exact 32-code compatibility test for two outliers in same free-coordinate symbol.
Uses Brouwer et al. Lemma5.2(ii): each five-trit zero-sum code has size<=11, unique size11 up to coordinate perms and translations.
Thus any 32-word H1 section has 10,11,11 counts on each coordinate. Enumerate both 11-sets, complete an exact 10-clique.
"""
from itertools import product,permutations,combinations
from collections import Counter
W=list(product(range(3),repeat=5));ix={w:i for i,w in enumerate(W)};D=lambda a,b:sum(x!=y for x,y in zip(a,b));C={(0,)*5}
for p in ((0,1,2,2,1),(0,2,1,1,2)):
 for j in range(5):C.add(p[j:]+p[:j])
assert len(C)==11 and min(D(a,b) for a,b in combinations(C,2))>=3 and all(sum(w)%3==0 for w in C)
N=len(W);B=[sum(1<<j for j,y in enumerate(W) if D(x,y)<=1) for x in W];adj=[sum(1<<j for j,y in enumerate(W) if D(x,y)>=3) for x in W]
def bits(m):
 while m:
  w=m&-m;m-=w;yield w.bit_length()-1
permsets={tuple(sorted(tuple(w[i] for i in p) for w in C)) for p in permutations(range(5))};T={s:[w for w in W if sum(w)%3==s] for s in range(3)};L={}
for s in range(3):
 images={sum(1<<ix[tuple((a+b)%3 for a,b in zip(w,t))] for w in E) for E in permsets for t in T[s]}; L[s]=[]
 for x in sorted(images):
  h=0
  for j in bits(x):h|=B[j]
  L[s].append((x,h))
assert len(permsets)==6 and all(len(L[s])==486 for s in L)
Z=[]
for a in range(4):
 for b in range(7-a):
  c=6-a-b
  if (b+2*c)%3!=1:Z.append((0,)*a+(1,)*b+(2,)*c)

def completion(P,k):
 if k==0:return []
 if P.bit_count()<k:return None
 # greedy independent color classes of compatibility graph, branch reversed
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

for z in Z:
 cols=[]
 for i in range(6):
  pools=[];choices=[]
  for a in range(3):
   P=sum(1<<j for j,w in enumerate(W) if (sum(w)+a)%3==1 and D(w[:i]+(a,)+w[i:],(0,)*6)>=3 and D(w[:i]+(a,)+w[i:],z)>=3)
   pools.append(P);choices.append([v for v in L[(1-a)%3] if v[0]&~P==0])
  raw=sum(len(choices[a])*len(choices[b]) for a,b in combinations(range(3),2));cols.append((raw,i,pools,choices))
 raw,i,pools,choices=min(cols,key=lambda x:x[0]);cnt=0;checks=0;found=None
 for a,b in combinations(range(3),2):
  c=3-a-b
  for A,AH in choices[a]:
   for B,BH in choices[b]:
    if AH&B:continue
    cnt+=1;R=pools[c]&~(AH|BH)
    if R.bit_count()<10:continue
    checks+=1;take=completion(R,10)
    if take is None:continue
    S=[]
    for v,X in ((a,list(bits(A))),(b,list(bits(B))),(c,take)):
     S.extend(W[x][:i]+(v,)+W[x][i:] for x in X)
    assert len(S)==32 and all(sum(w)%3==1 and D(w,(0,)*6)>=3 and D(w,z)>=3 for w in S) and all(D(x,y)>=3 for x,y in combinations(S,2));found=S;break
   if found:break
  if found:break
 print('z',''.join(map(str,z)),'coordinate',i,'raw pairs',raw,'compatible',cnt,'clique checks',checks,'FOUND' if found else 'EXCLUDED',flush=True)
 if found:open('/tmp/a373-affine32-'+''.join(map(str,z))+'.txt','w').write('\n'.join(''.join(map(str,x)) for x in sorted(found))+'\n')
