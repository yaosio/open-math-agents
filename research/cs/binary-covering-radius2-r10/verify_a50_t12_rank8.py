from itertools import combinations_with_replacement,product,permutations
from collections import Counter
import json
# Independent direct orbit enumeration of generator multisets.
profiles={}
for v in combinations_with_replacement(range(8),12):
 if len([u for u in range(1,8) if sum((u&x).bit_count()%2 for x in v)>=4 and sum((u&x).bit_count()%2 for x in v)%2==0])!=7:continue
 C=Counter(v);key=(C[0],tuple(sorted([c for k,c in C.items() if k],reverse=True)));profiles.setdefault(key,[]).append(v)
def rank(vs):
 s={0}
 for x in vs:
  if x in s:continue
  s|={x^y for y in s}
 return len(s).bit_length()-1
def walsh(v):
 return [sum(x*(1-2*((i&j).bit_count()%2)) for j,x in enumerate(v)) for i in range(len(v))]
def direct_inverse(v):
 w=walsh(v);n=len(v)
 if any(x<0 or x%n for x in w):return None
 return tuple(x//n for x in w)
def opts(k):
 A={};B={}
 for g,D in ((0,A),(1,B)):
  for w in range(0,17,2):
   if w%4!=(0 if g else 2):continue
   r=w*w//2-(12-2*k)**2-23
   if abs(r)<=59:D[r]=True
 p={}
 for a,b in product(A,B):
  if (a+b)%4 or (a-b)%4!=2 or abs(a+b)>20 or abs(a-b)>98:continue
  p.setdefault((a+b)//2,set()).add((a-b)//2)
 return p
# Independent inverse for 3-bit prefixes; split actual SMALL mass explicitly.
def possible(basis):
 masks=[0]
 for x in basis:masks += [x^v for v in masks]
 n=len(masks);D=[{10:{49}}]+[opts(min(x.bit_count(),12-x.bit_count())) for x in masks[1:]]
 m=n//2;prefix=[];tested=0;extensions=0
 for a in product(*(d.keys() for d in D[:m])):
  x=direct_inverse(a)
  if x is None:continue
  for b in product(*(d[v] for d,v in zip(D[:m],a))):
   y=direct_inverse(b)
   if y is not None:prefix.append((x,y))
 for x,y in prefix:
  for split in product(*(range(v+1) for v in x)):
   sm=walsh(tuple(2*v-q for v,q in zip(split,x)))
   if any(v not in d for v,d in zip(sm,D[m:])):continue
   extensions+=1
   for big in product(*(d[v] for d,v in zip(D[m:],sm))):
    tested+=1;z=walsh(big)
    if all(abs(v)<=m*q and (v-m*q)%(2*m)==0 for v,q in zip(z,y)):
     return True,len(prefix),extensions,tested
 return False,len(prefix),extensions,tested
certs=json.load(open('a50-t12-rank8-certs.json'))
seen=set();total=Counter();memo={}
maps=[]
for a,b,c in permutations(range(1,8),3):
 if c==a^b:continue
 maps.append((0,a,b,a^b,c,a^c,b^c,a^b^c))
for cert in certs:
 key=cert['zero'],tuple(cert['groups']);assert key in profiles and key not in seen;seen.add(key)
 bs=cert['basis'];assert rank(bs+[4095])==len(bs)+1
 if 'col' in cert:
  col=cert['col'];orbit={tuple(sorted(p[x] for x in col)) for p in maps};assert set(profiles[key])<=orbit
  vv=[col]
 else:
  # arbitrary assignment of sorted nonzero multiplicities to different colors
  vv=[[0]*key[0]+[i for i,s in enumerate(key[1],1) for _ in range(s)]]
 for col in vv:
  for w in bs:
   v=0
   for i,c in enumerate(col):
    if w>>i&1:v^=c
   assert v==0
 # May add h independently to each basis vector to make gamma=0; on all combinations
 # gamma then zero. Fourier-square depends only on restriction's weight up to complement.
 sig=tuple(bs)
 if sig not in memo:memo[sig]=possible(bs)
 yes,p,e,t=memo[sig];assert not yes;total.update(prefix=p,extensions=e,tests=t)
 print('PASS',key,'d',len(bs),'prefix',p,'small lifts',e,'large tests',t,flush=True)
assert seen==set(profiles)
print('PASS',len(seen),'complete groups',len(memo),'distinct certificates',dict(total),flush=True)
