"""Exact local rank4 X5 profile bounds using summed quotient costs and local e(B)."""
import itertools,collections,json,functools
D=json.load(open('a49-X5-corrected-plane-LP-rem.json'))
R=collections.defaultdict(list);E=0
for l in open('a49-X5-extension-min-cost.log'):
 if l.startswith('E '):E=int(l.split()[1]);continue
 p=l.split();e,b,t,inside=map(int,p[:4]);lower=int(p[7])
 if p[-1]=='True':R[E].append((e,b,t,inside,lower))
Xshapes=[{0,1,2,4,8},{0,1,2,3,4}]
@functools.lru_cache(None)
def gen(h,rem,eb,cap):
 if eb>cap:return frozenset()
 if rem==0:return frozenset([(tuple(h[j]+h[j+5]for j in range(1,5)),eb)])
 out=set()
 for j in range(10):
  if j%5!=4 and h[j]:
   a=list(h);a[j]-=1;a[j+1]+=1
   out|=gen(tuple(a),rem-1,eb+(j>=5),cap)
 return frozenset(out)
def local(E,e,b,t,inside,lower,X):
 out=set();seen=set()
 cap=(E-98-lower)//2
 cap-=cap%2 # e(B) even
 if cap<0:return out
 poss=set(range(16))-X
 for u in itertools.combinations(poss,b-5):
  for v in itertools.combinations(poss-set(u),t-5):
   B=X|set(u);T=X|set(v)
   C=collections.Counter(x^y for x in B for y in T)
   if max(C.values())>5:continue
   lo=[max(1,C[j])for j in range(16)]
   rem=16+e-sum(lo)
   if rem<0:continue
   for g in (range(16)if inside else [None]):
    S={x^g for x in B}if inside else set()
    eb=sum(lo[j]-1 for j in S)
    if eb>cap:continue
    h=tuple(sum(lo[j]==r and ((j in S)==bool(flag))for j in range(1,16))for flag in range(2)for r in range(1,6))
    seen.add((h,rem,eb,cap))
 for state in seen:
  for h,eb in gen(*state):
   a=list(h);a[3]+=1;out.add(tuple(a))
 return out
P={}
for E,tuples in R.items():
 for e,b,t,inside,c in tuples:
  # previous exact e25 refinement: only B6/T6, E>=123.
  if e==25 and (b,t)!=(6,6):continue
  if e==25 and E<126:continue
  for sh,X in enumerate(Xshapes):
   out=local(E,e,b,t,inside,c,X)
   P.setdefault((E,e,sh),set()).update(out)
 print('E',E,'profiles',[(e,sh,len(P[E,e,sh]))for (EE,e,sh) in P if EE==E],flush=True)
caps={}
for S,hs in D.items():
 for h in hs:
  if not h[3]:continue
  E=sum((i+1)**2*n for i,n in enumerate(h))
  base=19 if E==98 else 21
  cap=[]
  for sh in range(2):
   m=max([e for (EE,e,k),r in P.items()if EE==E and k==sh and any(all(x<=y for x,y in zip(v,h))for v in r)]+[base])
   cap.append(m)
  caps[str(h)]=cap
  print(S,E,h[:4],cap)
json.dump(caps,open('a49-X5-local-cost-caps.json','w'))
