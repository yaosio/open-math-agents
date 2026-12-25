from incidence_large_bin_domains import domains,run,read
from collections import Counter,defaultdict
from itertools import permutations,product
from math import prod
import sys
def autos(B):
 n=7;idx={p:i for i,b in enumerate(B)for p in b}
 E=[(idx[2*i],idx[2*i+1])for i in range(n)]
 G=defaultdict(list)
 for i,(u,v) in enumerate(E):G[tuple(sorted((u,v)))].append(i)
 out=[]
 for P in permutations(range(len(B))):
  if Counter(tuple(sorted((P[u],P[v])))for u,v in E)!=Counter(tuple(sorted(x))for x in E):continue
  choices=[]
  for (u,v),ids in G.items():
   target=G[tuple(sorted((P[u],P[v])))]
   choices.append([list(zip(ids,Q))for Q in permutations(target)])
  for pair in product(*choices):
   mapping=dict(x for a in pair for x in a)
   loops=[i for i,(u,v) in enumerate(E)if u==v]
   for flips in product(range(2),repeat=len(loops)):
    f=dict(zip(loops,flips));m=[]
    for i,(u,v) in enumerate(E):
     k=mapping[i];z=f[i]if u==v else int(E[k][0]!=P[u]);m.extend((2*k+z,2*k+(1-z)))
    out.append(tuple(m))
 return out
def transform(a,g,m):
 b=[0]*14;t=0
 for e,q in enumerate(a):
  b[m[e]]=sum(1<<m[p]for p in range(14)if q>>p&1)
 for i in range(7):
  e=m[2*i+(g>>i&1)];t|=(e&1)<<(e//2)
 return tuple(b),t
if __name__=='__main__':
 for t,c,B in read('complement-rank3-bridgeless-n7.txt'):
  if t not in list(map(int,sys.argv[1:])):continue
  _,_,_,_,K=run(B);j=max(range(len(B)),key=lambda j:len(B[j]));A=autos(B);seen=set();boxes=[]
  for Q,G in K:
   for g in G:
    base,D,cap=domains(B,Q,g,j)
    key=min(transform(base,g,m)for m in A)
    if key in seen:continue
    seen.add(key)
    W=sum(1<<(e//2)for e in range(14)if (g>>(e//2)&1)!=e%2 and not cap[e])
    # every variable must change. If the non-goal direction can never
    # occur, its starting sign is opposite to its goal sign.
    starts=sum(1<<s for s in range(128)if (s^g)&W==W and ((s^g).bit_count()&1))
    assert starts
    raw=prod(map(len,D));boxes.append((raw,g,starts,base,B[j],D))
  boxes.sort()
  with open(f'incidence-large-boxes-{t}.txt','w')as f:
   print(len(boxes),file=f)
   for raw,g,starts,base,Bj,D in boxes:
    print(raw,g,starts&((1<<64)-1),starts>>64,len(Bj),file=f)
    print(*base,file=f)
    for e,d in zip(Bj,D):print(e,len(d),*d,file=f)
  print(t,'automorphisms',len(A),'goal-prefix orbit boxes',len(boxes),'sum raw upper',sum(x[0]for x in boxes),'max raw',max(x[0]for x in boxes),flush=True)
