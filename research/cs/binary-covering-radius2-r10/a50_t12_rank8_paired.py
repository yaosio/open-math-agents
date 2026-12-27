from itertools import product,combinations
from collections import Counter
from functools import lru_cache
from a50_t12_group_screen import opts,compositions,rank
# R projected by D-span annihilator h has exactly ten mass on h=0,49 on h=1.
@lru_cache(None)
def pairs(k,g):
 return tuple(((a+b)//2,(a-b)//2) for a in opts[k,g] for b in opts[k,g^1] if abs(a+b)<=20 and (a+b)%4==0 and abs(a-b)<=98 and (a-b)%4==2)
@lru_cache(None)
def feasible(sig):
 # only existence at maximal dimension; all preceding tables retained, pair-valued butterfly
 if len(sig)==1:return [((10,),(49,))]
 half=len(sig)//2;old=feasible(sig[:half]);ans=[]
 if not old:return ans
 for h0,h1 in old:
  layers=[[((a,),(b,)) for a,b in ch] for ch in sig[half:]]
  step=1
  while step<half:
   bound0=[sum(h0[j::(2*step)]) for j in range(2*step)]
   bound1=[sum(h1[j::(2*step)]) for j in range(2*step)]
   nxt=[]
   for i in range(0,len(layers),2):
    out=[]
    for a,b in layers[i]:
     for c,d in layers[i+1]:
      x=tuple(u+v for u,v in zip(a,c))+tuple(u-v for u,v in zip(a,c))
      if not all(abs(v)<=2*q and (v-2*q)%4==0 for v,q in zip(x,bound0)):continue
      y=tuple(u+v for u,v in zip(b,d))+tuple(u-v for u,v in zip(b,d))
      if not all(abs(v)<=2*q and (v-2*q)%4==0 for v,q in zip(y,bound1)):continue
      out.append((tuple(v//2 for v in x),tuple(v//2 for v in y)))
    nxt.append(out)
   layers=nxt;step*=2
   if any(not x for x in layers):break
  if step==half:
   for a,b in layers[0]:
    if all(abs(v)<=q and (v-q)%2==0 for v,q in zip(a,h0)) and all(abs(v)<=q and (v-q)%2==0 for v,q in zip(b,h1)):
     ans.append((tuple((q+v)//2 for v,q in zip(a,h0))+tuple((q-v)//2 for v,q in zip(a,h0)),tuple((q+v)//2 for v,q in zip(b,h1))+tuple((q-v)//2 for v,q in zip(b,h1))))
 return ans
def signature(bs,g):
 v=[0]
 for x in bs:v += [w^x for w in v]
 return (((10,49),),)+tuple(pairs(min(x.bit_count(),12-x.bit_count()),(x&g).bit_count()%2) for x in v[1:])
if __name__=='__main__':
 import sys
 dmax=int(sys.argv[1]);groups=set()
 for c in compositions(12,8):
  wh=[sum(c[i] for i in range(1,8) if (i&j).bit_count()%2) for j in range(1,8)]
  if min(wh)>=4 and not any(x%2 for x in wh):groups.add((c[0],tuple(sorted([x for x in c[1:] if x],reverse=True))))
 for z,gs in sorted(groups):
  if z>=2:continue
  sizes=[z]+list(gs);bl=[];i=0
  for s in sizes:bl.append(list(range(i,i+s)));i+=s
  ed=[1<<i for i in bl[0]]+[(1<<a)|(1<<b) for b0 in bl[1:] for a,b in combinations(b0,2)]
  pats=Counter()
  for L in product(*(range(s+1) for s in sizes)):
   if sum(L)%2:continue
   g=sum(1<<a for B,l in zip(bl,L) for a in B[:l]);bad=False
   # h's free choice makes gamma value on each independent restriction arbitrary,
   # but switching lift changes sign of Rlarge, so gamma can normalize to all zero
   # on the chosen subspace. Keep all gamma variants for direct confirmation.
   seen=set()
   for d in range(2,min(dmax,len(ed))+1):
    for bs in combinations(ed,d):
     if rank(bs+(4095,))!=d+1:continue
     s=signature(bs,g)
     if s in seen:continue
     seen.add(s)
     if not feasible(s):pats[d]+=1;bad=True;break
    if bad:break
   if not bad:pats[0]+=1
  print(z,gs,dict(pats),'cache',feasible.cache_info().currsize,flush=True)
