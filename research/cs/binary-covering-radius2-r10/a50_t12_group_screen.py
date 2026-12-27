from itertools import product,combinations
from collections import Counter
from functools import lru_cache
import json
from a50_t13_group_screen import compositions,rank
N=12; M=59
opts={}
for k in range(7):
 for g in range(2):
  x=12-2*k
  opts[k,g]=tuple((w*w-2*x*x-46)//2 for w in range(0,17,2) if w%4==(0 if g else 2) and abs((w*w-2*x*x-46)//2)<=M)
@lru_cache(None)
def feasible(sig):
 if len(sig)==1:return [(M,)]
 old=feasible(sig[:len(sig)//2]); half=len(sig)//2
 if not old:return []
 ans=[]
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
      if all(abs(x)<=2*y and (x-2*y)%4==0 for x,y in zip(c,bound)):out.append(tuple(x//2 for x in c))
    nxt.append(out)
   layers=nxt;step*=2
   if any(not xs for xs in layers):break
  if step==half:
   for b in layers[0]:
    if all(abs(x)<=y and (x-y)%2==0 for x,y in zip(b,h)):ans.append(tuple((y+x)//2 for x,y in zip(b,h))+tuple((y-x)//2 for x,y in zip(b,h)))
 return ans
def sig(basis,gamma):
 v=[0]
 for w in basis:v += [x^w for x in v]
 return ((M,),)+tuple(opts[min((x&4095).bit_count(),N-(x&4095).bit_count()),(x&gamma).bit_count()%2] for x in v[1:])
def screen(r,maxdim):
 groups=set()
 for c in compositions(N,1<<r):
  wh=[sum(c[i] for i in range(1,1<<r) if (i&j).bit_count()%2) for j in range(1,1<<r)]
  if min(wh)>=4 and not any(x%2 for x in wh):groups.add((c[0],tuple(sorted([x for x in c[1:] if x],reverse=True))))
 for z,gs in sorted(groups):
  sizes=[z]+list(gs);bl=[];i=0
  for s in sizes:bl.append(list(range(i,i+s)));i+=s
  ed=[1<<i for i in bl[0]]+[ (1<<a)|(1<<b) for b0 in bl[1:] for a,b in combinations(b0,2)]
  if r==3:ed.append(1<<12) # rank8 case: pure D-constant direction, gamma1
  pats=Counter();reject=[]
  for L in product(*(range(s+1) for s in sizes)):
   if sum(L)%2:continue  # gamma zero on all-ones
   g=sum(1<<a for B,l in zip(bl,L) for a in B[:l]) | (4096 if r==3 else 0)
   bad=False
   for dim in range(1,maxdim+1):
    seen=set()
    for bs in combinations(ed,dim):
     if rank(bs)!=dim:continue
     # all-ones mask must not be in span -> characters quotient
     if rank(bs+(4095,))!=dim+1:continue
     s=sig(bs,g)
     if s in seen:continue
     seen.add(s)
     if not feasible(s):
      reject.append((L,bs));pats[dim]+=1;bad=True;break
    if bad:break
   if not bad:pats[0]+=1
  print(r,z,gs,'reject/survive',dict(pats),'cache',feasible.cache_info().currsize,flush=True)
if __name__=='__main__':
 import sys
 screen(int(sys.argv[1]),int(sys.argv[2]))
