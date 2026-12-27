from itertools import product, combinations
from collections import Counter
from functools import lru_cache
def compositions(n,k,p=()):
 if k==1:
  yield p+(n,);return
 for i in range(n+1):yield from compositions(n-i,k-1,p+(i,))
def masks_from(counts):
 return tuple(sum(counts[i] for i in range(1,8) if (i&v).bit_count()%2) for v in range(1,8))
groups=Counter()
for c in compositions(13,8):
 w=masks_from(c)
 if min(w)>=4 and all(x%2==0 for x in w):
  groups[(c[0],tuple(sorted((i for i in c[1:] if i),reverse=True)))]+=1
print('group types',len(groups),'labelled',sum(groups.values()),'valid with <=1 coloop',sum(v for k,v in groups.items() if k[0]<=1),flush=True)
opts={}
for k in range(1,7):
 for g in range(2):
  x=13-2*k
  opts[k,g]=tuple((w*w-2*x*x-46)//2 for w in range(0,17,2) if w%4==(2 if g==0 else 0) and -34 <= (w*w-2*x*x-46)//2 <=34)
def allowed(v, gamma):
 return opts[min(v.bit_count(),13-v.bit_count()),(v&gamma).bit_count()%2]
@lru_cache(None)
def histograms(sig):
 # Fourier signatures: after splitting into old basis and new coset, all exact
 if len(sig)==1:return [(34,)]
 old=histograms(sig[:len(sig)//2]); half=len(sig)//2
 if not old:return []
 ans=[]
 # Exact Walsh butterfly with consistency at each partial transform.
 # After j butterflies, values are character sums restricted to a
 # specified j-bit prefix; each has magnitude <= its h-mass and parity h-mass.
 for h in old:
  layers=[[(x,) for x in choices] for choices in sig[half:]]
  step=1
  while step<half:
   bound=[sum(h[j::(2*step)]) for j in range(2*step)]
   nxt=[]
   for i in range(0,len(layers),2):
    out=[]
    for a in layers[i]:
     for b in layers[i+1]:
      c=tuple(x+y for x,y in zip(a,b))+tuple(x-y for x,y in zip(a,b))
      if all(abs(x)<=2*y and (x-2*y)%4==0 for x,y in zip(c,bound)):
       out.append(tuple(x//2 for x in c))
    nxt.append(out)
   layers=nxt;step*=2
   if any(not xs for xs in layers):break
  if step==half:
   for b in layers[0]:
    if all(abs(x)<=y and (x-y)%2==0 for x,y in zip(b,h)):
     ans.append(tuple((y+x)//2 for x,y in zip(b,h))+tuple((y-x)//2 for x,y in zip(b,h)))
 return ans
def signatures(basis,gamma):
 vectors=[0]
 for v in basis:vectors += [v^u for u in vectors]
 return ((34,),)+tuple(allowed(v,gamma) for v in vectors[1:])
def group_setup(k):
 z,gs=k; edges=[]; basis=[]; blocks=[]; i=z
 if z:edges.append(1);basis.append(1)
 for s in gs:
  ids=list(range(i,i+s));i+=s;blocks.append(ids)
  edges.extend((1<<a)|(1<<b) for a,b in combinations(ids,2))
  basis.extend((1<<ids[0])|(1<<b) for b in ids[1:])
 return edges,basis,blocks
def rank(arr):
 b={}
 for v in arr:
  while v:
   x=v.bit_length()
   if x in b:v^=b[x]
   else:b[x]=v;break
 return len(b)
def screen(maxdim):
 surviving=[]; rejects=0
 for k,mult in sorted(groups.items()):
  z,gs=k
  if z>1:continue
  edges,basis,blocks=group_setup(k)
  # all size>=3 groups gamma constant; size2 either equal or disagree
  for bits in product(*[range(2) if s==2 else range(1) for s in gs]):
   gamma=(1 if z else 0)|sum(1<<ids[0] for b,ids in zip(bits,blocks) if b)
   # independent subset of lowweight char vectors; check each identified basis
   if sum(bits)>2:continue
   d=min(maxdim,len(basis))
   bad=False;seen=set()
   for bs in combinations(edges,d):
    if rank(bs)!=d:continue
    sig=signatures(bs,gamma)
    if sig in seen:continue
    seen.add(sig)
    if not histograms(sig):
     rejects+=1;bad=True;break
   if not bad:surviving.append((k,bits,len(basis),len(seen)))
  print('done',k,'surviving',sum(x[0]==k for x in surviving),'cache',histograms.cache_info().currsize,flush=True)
 print('DIM',maxdim,'rejects',rejects,'surviving',len(surviving));print(*surviving,sep='\n')
if __name__=='__main__':
 import sys
 screen(int(sys.argv[1]) if len(sys.argv)>1 else 4)
