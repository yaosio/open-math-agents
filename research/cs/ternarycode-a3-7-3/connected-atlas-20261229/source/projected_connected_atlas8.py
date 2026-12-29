"""Complete connected geometric projection obstructions, using the <=7-vertex two-color gluing lemma."""
from itertools import product,combinations,permutations
from collections import Counter,defaultdict
from functools import lru_cache
from math import prod,factorial
import json,time,sys
F=list(product(range(3),repeat=5));ix={w:i for i,w in enumerate(F)}
def nbr(w):
 for c in range(5):
  for a in range(3):
   if a!=w[c]:yield w[:c]+(a,)+w[c+1:]
def canon(W):
 k=len(W);D=[[sum(a!=b for a,b in zip(u,v)) for v in W] for u in W]
 labs=[tuple(sorted(r)) for r in D]
 while True:
  sig=[(labs[i],tuple(sorted((labs[j],D[i][j]) for j in range(k) if j!=i))) for i in range(k)]
  d={a:i for i,a in enumerate(sorted(set(sig)))};nl=[d[s] for s in sig]
  if len(set(nl))==len(set(labs)):labs=nl;break
  labs=nl
 g=defaultdict(list)
 for i,z in enumerate(labs):g[z].append(i)
 gg=[g[z] for z in sorted(g)]
 best=None
 for pp in product(*(permutations(a) for a in gg)):
  p=sum(pp,());cs=[]
  for j in range(5):
   d={};v=0
   for i in p:
    x=W[i][j]
    if x not in d:d[x]=len(d)
    v=v*3+d[x]
   cs.append(v)
  q=tuple(sorted(cs))
  if best is None or q<best:best=q
 return best
def rows(key,k):
 return [tuple((x//3**(k-1-i))%3 for x in key) for i in range(k)]
@lru_cache(None)
def signatures(k):
 E=list(combinations(range(k),2));m=len(E)
 part=sorted({sum(1<<j for j,(a,b) in enumerate(E) if p[a]!=p[b]) for p in product(range(3),repeat=k)})
 S=sorted({(a|b,a&b) for i,a in enumerate(part) for b in part[i:]});n=len(S)
 B1=[];B2=[]
 for i in range(m):
  a=bytearray((n+7)//8);b=bytearray((n+7)//8)
  for j,(x,y) in enumerate(S):
   if x>>i&1:a[j//8]|=1<<(j%8)
   if y>>i&1:b[j//8]|=1<<(j%8)
  B1.append(int.from_bytes(a,'little'));B2.append(int.from_bytes(b,'little'))
 return E,B1,B2,(1<<n)-1
def possible(W):
 k=len(W);E,A,B,z=signatures(k)
 for i,(a,b) in enumerate(E):
  d=sum(x!=y for x,y in zip(W[a],W[b]))
  if d==0:return False
  if d==1:z&=B[i]
  elif d==2:z&=A[i]
  if not z:return False
 return True
if __name__=='__main__':
 prev={tuple(x) for x in json.load(open('/tmp/a373-connected-atlas-k7.json'))};allbad=json.load(open('/tmp/a373-connected-atlas.json'));t0=time.monotonic()
 for k in range(8,int(sys.argv[1])+1):
  t=time.monotonic();new=set();raw=0
  for key in prev:
   W=rows(key,k-1);U=set(W);n=set(x for w in W for x in nbr(w))-U
   for x in n:
    raw+=1;v=tuple(sorted(U|{x}))
    new.add(canon(v))
  bad=[];star=0;imposs=0
  for key in new:
   W=rows(key,k)
   if max(sum(sum(a!=b for a,b in zip(x,y))==1 for y in W) for x in W)>4:star+=1;continue
   if possible(W):continue
   imposs+=1
   if all(possible(W[:i]+W[i+1:]) for i in range(k)):bad.append(key)
  allbad[k]=[rows(q,k) for q in sorted(bad)];prev=new
  print(k,'raw extensions',raw,'canonical connected sets',len(new),'degree5+',star,'infeasible rest',imposs,'minimal',len(bad),'sec',time.monotonic()-t,flush=True)
  json.dump(allbad,open('/tmp/a373-connected-atlas.json','w'),indent=2)
  json.dump(sorted(new),open(f'/tmp/a373-connected-atlas-k{k}.json','w'))
 print('total',time.monotonic()-t0,flush=True)
