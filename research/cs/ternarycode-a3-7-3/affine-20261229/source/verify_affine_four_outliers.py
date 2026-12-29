"""Independent exact replay: choose a coordinate and enumerate the small number of eligible pairs directly, no precomputed compatibility matrices or solver. Any leftover 8/9-set tested by independent include/exclude branching."""
from itertools import product,permutations,combinations
from functools import lru_cache
W=list(product(range(3),repeat=5));N=len(W);ix={w:i for i,w in enumerate(W)};d=lambda a,b:sum(x!=y for x,y in zip(a,b));NB=[sum(1<<j for j,y in enumerate(W) if d(x,y)<=1) for x in W];G=[sum(1<<j for j,y in enumerate(W) if d(x,y)>=3) for x in W]
def bits(z):
 while z:
  w=z&-z;z-=w;yield w.bit_length()-1

def mask(R):return sum(1<<ix[w] for w in R)
def forbidden(x):
 b=0
 for j in bits(x):b|=NB[j]
 return b
base=[tuple(map(int,x)) for x in ('00000','01221','12210','22101','21012','10122','02112','21120','11202','12021','20211')];assert len(base)==11 and min(d(a,b) for a,b in combinations(base,2))==3
T={s:[w for w in W if sum(w)%3==s] for s in range(3)};E={tuple(sorted(tuple(w[i] for i in p) for w in base)) for p in permutations(range(5))};X0=[[tuple(map(int,x)) for x in l.split()] for l in open('/tmp/a373-zero5-10.txt')];L={};F={};U={};NBS={};validmask={s:mask(T[s]) for s in range(3)}
for s in range(3):
 L[s,11]=sorted({mask([tuple((a+b)%3 for a,b in zip(w,t)) for w in R]) for R in E for t in T[s]});assert len(L[s,11])==486
 L[s,10]=sorted({mask([((w[0]+s)%3,)+w[1:] for w in R]) for R in X0});assert len(L[s,10])==24300
for key,M in L.items():
 U[key]=(1<<len(M))-1;J=[0]*N
 for i,x in enumerate(M):
  for v in bits(x):J[v]|=1<<i
 F[key]=J;NBS[key]=[forbidden(x) for x in M]
@lru_cache(maxsize=12000)
def eligible(s,k,P):
 bad=0
 for v in bits(validmask[s]&~P):bad|=F[s,k][v]
 return U[s,k]&~bad
# Independent decision clique with degree prune, no greedy coloring branch.
def has(P,k):
 if k<=0:return True
 if P.bit_count()<k:return False
 while P:
  if P.bit_count()<k:return False
  vals=[((P&G[v]).bit_count(),v) for v in bits(P)];bad=sum(1<<v for c,v in vals if c<k-1)
  if bad:P&=~bad;continue
  _,v=min(vals);return has(P&G[v],k-1) or has(P&~(1<<v),k)
 return False
W6=[w for w in product(range(3),repeat=6) if sum(w)%3==1];zero=(0,)*6;O=[w for w in product(range(3),repeat=6) if sum(w)%3!=1];safe={x:sum(1<<j for j,w in enumerate(W6) if d(x,w)>=3) for x in O};sect=[[( (1-x[i])%3,ix[x[:i]+x[i+1:]]) for x in W6] for i in range(6)]
P0=[tuple(tuple(map(int,x)) for x in l.split()) for l in open('/tmp/a373-four-outlier-profiles.txt')];assert len(P0)==5201
raw=[0,0,0];checked=[0,0,0];compat=[0,0,0];largest=[0,0,0]
for vs in P0:
 P=safe[zero]
 for x in vs:P&=safe[x]
 opts=[]
 for i in range(6):
  pools=[0]*3
  for j in bits(P):s,v=sect[i][j];pools[s]|=1<<v
  E0={(s,k):eligible(s,k,pools[s]) for s in range(3) for k in (10,11)};a=[E0[s,10].bit_count() for s in range(3)];b=[E0[s,11].bit_count() for s in range(3)]
  est=(min(a[x]*a[y] for x,y in combinations(range(3),2)) if min(a)>0 else 0,sum(b[x]*a[y] for x,y in permutations(range(3),2) if pools[3-x-y].bit_count()>=9),sum(b[x]*b[y] for x,y in combinations(range(3),2) if pools[3-x-y].bit_count()>=8))
  opts.append((est,pools,E0))
 for typ in range(3):
  est,pools,E0=min(opts,key=lambda x:x[0][typ]);raw[typ]+=est[typ]
  if not est[typ]:continue
  k,h,l=[(10,10,10),(11,10,9),(11,11,8)][typ]
  if typ==0:order=[min(combinations(range(3),2),key=lambda x:E0[x[0],10].bit_count()*E0[x[1],10].bit_count())]
  else:order=permutations(range(3),2) if typ==1 else combinations(range(3),2)
  for a,b in order:
   c=3-a-b
   if pools[c].bit_count()<l:continue
   for i in bits(E0[a,k]):
    X=L[a,k][i];BX=NBS[a,k][i]
    for j in bits(E0[b,h]):
     checked[typ]+=1;Y=L[b,h][j]
     if BX&Y:continue
     compat[typ]+=1;R=pools[c]&~(BX|NBS[b,h][j]);largest[typ]=max(largest[typ],R.bit_count())
     if R.bit_count()<l:continue
     if l==10:assert eligible(c,10,R)==0
     else:assert not has(R,l)
print('VERIFIED all',len(P0),'profiles','raw proxy',raw,'literal pair checks',checked,'compatible',compat,'max third pools',largest,flush=True)
