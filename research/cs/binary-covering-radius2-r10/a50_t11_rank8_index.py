from itertools import product,combinations,combinations_with_replacement
from functools import lru_cache
from collections import Counter,defaultdict
import sys,time
N=11;M=82
SM,LG,HG=map(int,sys.argv[1:4])
O={}
for k in range(6):
 for g in range(2):
  O[k,g]=tuple(sorted(set((w*w-2*(11-2*k)**2-46)//2 for w in range(0,17,2) if w%4==(0 if g else 2) and abs((w*w-2*(11-2*k)**2-46)//2)<=82)))
@lru_cache(None)
def pairs(k,g):
 return tuple(((a+b)//2,(a-b)//2) for a,b in product(O[k,g],O[k,g^HG]) if (a+b-2*SM)%4==0 and (a-b-2*LG)%4==0 and abs(a+b)<=2*SM and abs(a-b)<=2*LG)
def rank(vs):
 v={0}
 for x in vs:
  if x not in v:v|={x^y for y in v}
 return len(v).bit_length()-1
def signature(bs,g):
 v=[0]
 for x in bs:v += [w^x for w in v]
 return (((SM,LG),),)+tuple(pairs(min(x.bit_count(),N-x.bit_count()),(x&g).bit_count()%2) for x in v[1:])
@lru_cache(None)
def low(sig):
 if len(sig)==1:return [((SM,),(LG,))]
 half=len(sig)//2;old=low(sig[:half]);ans=[]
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
def expand(x,j):return (x&((1<<j)-1))|((x>>j)<<(j+1))
@lru_cache(None)
def marg(h,j):
 return tuple(tuple(v[expand(x,j)]+v[expand(x,j)|(1<<j)] for x in range(len(v)//2)) for v in h)
@lru_cache(None)
def join(sig):
 d=len(sig).bit_length()-1
 if d<=3:return low(sig)
 m=len(sig)//2;L=[join(tuple(sig[expand(i,j)] for i in range(m))) for j in range(d)]
 if any(not l for l in L):return []
 idx=[]
 for j in range(d-1):
  q=defaultdict(list)
  for h in L[j]:q[marg(h,d-2)].append(h)
  idx.append(q)
 out=[]
 for h in L[-1]:
  cand=[idx[j][marg(h,j)] for j in range(d-1)]
  if any(not l for l in cand):continue
  sel={}
  order=sorted(range(d-1),key=lambda j:len(cand[j]))
  def rec(k):
   if k<d-1:
    j=order[k]
    for v in cand[j]:
     if any(marg(v,a-(a>j))!=marg(w,j-(j>a)) for a,w in sel.items()):continue
     sel[j]=v;rec(k+1);del sel[j]
    return
   p=[]
   for layer in range(2):
    cur=[]
    for root in range(h[layer][0]+1):
     x=[-1]*m;x[0]=root;ok=True
     for u in range(m):
      for b in range(d-1):
       v=u^(1<<b);w=(u&((1<<b)-1))|((u>>(b+1))<<b);q=sel[b][layer][w]-x[u]
       if not 0<=q<=h[layer][v] or (x[v]!=-1 and x[v]!=q):ok=False;break
       x[v]=q
      if not ok:break
     if ok:
      f=tuple(x)+tuple(q-v for q,v in zip(h[layer],x));z=sum(v*(1-2*(i.bit_count()%2)) for i,v in enumerate(f));cur.append((f,z))
    p.append(cur)
   for (a,u),(b,v) in product(*p):
    if (u,v) in sig[-1]:out.append((a,b))
  rec(0)
 return out

from a50_marginal_index_pair import build_pair_solver
join=build_pair_solver(low)
if __name__=='__main__':
 dmax=int(sys.argv[4]);groups=set()
 for col in combinations_with_replacement(range(4),11):
  w=[sum((x&v).bit_count()%2 for x in col) for v in range(1,4)]
  if min(w)>=4 and not any(x%2 for x in w):
   c=Counter(col);groups.add((c[0],tuple(sorted([n for k,n in c.items() if k],reverse=True))))
 for z,gs in sorted(groups):
  bl=[];i=0
  for s in (z,)+gs:bl.append(list(range(i,i+s)));i+=s
  ed=[1<<i for i in bl[0]]+[(1<<b[0])|(1<<a) for b in bl[1:] for a in b[1:]]
  co=Counter();t=time.monotonic()
  for L in ([(0,)*(1+len(gs))] if HG else product(range(z+1),*(range(s//2+1) for s in gs))):
   g=sum(1<<a for B,l in zip(bl,L) for a in B[:l]);seen=set();bad=False
   for d in range(2,dmax+1):
    for bs in combinations(ed,d):
     if rank(bs+(2047,))!=d+1:continue
     s=signature(bs,g)
     if s in seen:continue
     seen.add(s)
     if not join(s):co[d]+=1;bad=True;break
    if bad:break
   if not bad:co[0]+=1
  print(SM,LG,z,gs,dict(co),'cache',join.cache_info().currsize,'sec',time.monotonic()-t,flush=True)
