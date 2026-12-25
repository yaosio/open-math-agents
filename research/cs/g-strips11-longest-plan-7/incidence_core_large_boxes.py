from incidence_early_trigger_bound import *
from complement_incidence_topologies import bins,total
from incidence_goal_envelope import envelope
from incidence_large_bin_boxes import transform
from itertools import product,permutations
from collections import defaultdict,Counter
from math import prod
import sys
def opts(e,b,n):
 vals=[sum(1<<x for x in q if x is not None)for q in product(*[[None]+[p for p in b if p//2==k]for k in range(n)if k!=e//2])]
 return vals+[1<<(e^1)]
def rawopts(b,n):
 N=1<<n
 for q in product(*(opts(e,b,n)for e in b)):
  R={p:set()for p in b}
  for e,ps in zip(b,q):
   for p in b:
    if p!=e^1 and ps>>p&1:R[p].add(e)
  for p in b:
   for r in b:
    if p in R[r]:R[r]|=R[p]
  C={e:[0 if not ps or not (t:=sum((g>>(f//2)&1)==f%2 for f in R[e]|{e})) else 51 if e in R[e] else t for g in range(N)]for e,ps in zip(b,q)}
  valid=[all(C[e][g]>=ps.bit_count() and (ps or (g>>(e//2)&1)!=e%2)for e,ps in zip(b,q))for g in range(N)]
  if not any(valid):continue
  U=any(ps==1<<(e^1)for e,ps in zip(b,q))
  yield q,C,U,valid
def autos(B,n,j):
 idx={p:i for i,b in enumerate(B)for p in b};E=[(idx[2*i],idx[2*i+1])for i in range(n)];G=defaultdict(list)
 for i,(u,v) in enumerate(E):G[tuple(sorted((u,v)))].append(i)
 out=[]
 for P in permutations(range(len(B))):
  if P[j]!=j or Counter(tuple(sorted((P[u],P[v])))for u,v in E)!=Counter(tuple(sorted(x))for x in E):continue
  choices=[]
  for (u,v),ids in G.items():
   target=G[tuple(sorted((P[u],P[v])))]
   choices.append([list(zip(ids,Q))for Q in permutations(target)])
  for pair in product(*choices):
   mapping=dict(x for a in pair for x in a);loops=[i for i,(u,v) in enumerate(E)if u==v]
   for flips in product(range(2),repeat=len(loops)):
    f=dict(zip(loops,flips));m=[]
    for i,(u,v) in enumerate(E):
     k=mapping[i];z=f[i]if u==v else int(E[k][0]!=P[u]);m.extend((2*k+z,2*k+(1-z)))
    out.append(tuple(m))
 return out
def trans(a,g,m,n):
 b=[0]*(2*n);t=0
 for e,q in enumerate(a):b[m[e]]=sum(1<<m[p]for p in range(2*n)if q>>p&1)
 for i in range(n):
  e=m[2*i+(g>>i&1)];t|=(e&1)<<(e//2)
 return tuple(b),t
def coreboxes(n,E,B,L):
 N=1<<n;j=max(range(len(B)),key=lambda j:len(B[j]));D=[list(rawopts(b,n))if i!=j else [None]for i,b in enumerate(B)];A=autos(B,n,j);Env=envelope(B);seen=set();out=[]
 proj=[]
 for S in range(1,1<<n):
  d=bound(norm(tuple(e for i,e in enumerate(E)if not(S>>i&1))));c=(L-1-d)//(d+1)
  if c>=S.bit_count():proj.append((tuple(i for i in range(n)if S>>i&1),c))
 O={e:opts(e,B[j],n)for e in B[j]}
 for Q in product(*D):
  U=sum(1<<i for i,x in enumerate(Q)if x is not None and x[2])|(1<<j)
  base=[0]*(2*n)
  for i,x in enumerate(Q):
   if i!=j:
    for e,ps in zip(B[i],x[0]):base[e]=ps
  for g in range(N):
   if Env[U][g]<L or any(x is not None and not x[3][g]for x in Q):continue
   T={2*i+(g>>i&1)for i in range(n)};cap=[51 if T&set(B[j]) else 0]*(2*n);lo=[0]*(2*n)
   for i,x in enumerate(Q):
    if i==j:continue
    for e,ps in zip(B[i],x[0]):cap[e]=x[1][e][g];lo[e]=ps.bit_count()
   if any(not cap[e]for e in T)or any(cap[e]<lo[e^1]-int((e^1)in T)for e in range(2*n)):continue
   q=[2*min(cap[2*i+(g>>i&1)],cap[2*i+(1-(g>>i&1))])+int(cap[2*i+(g>>i&1)]>cap[2*i+(1-(g>>i&1))])for i in range(n)]
   if any(sum(q[i]for i in S)<=c for S,c in proj):continue
   key=min(trans(base,g,m,n)for m in A)
   if key in seen:continue
   seen.add(key)
   Z=[]
   for e in B[j]:
    upper=cap[e^1]+int(e in T)
    minimum=int(e in T or lo[e^1]-int((e^1)in T)>0)
    Z.append([x for x in O[e]if minimum<=x.bit_count()<=upper])
   if not all(Z):continue
   W=sum(1<<(e//2)for e in range(2*n)if e not in T and not cap[e])
   starts=sum(1<<s for s in range(N)if (s^g)&W==W and ((s^g).bit_count()%2==L%2))
   if not starts:continue
   raw=prod(map(len,Z));out.append((raw,g,starts,base,B[j],Z))
 return out,len(A)
if __name__=='__main__':
 n=int(sys.argv[1]);R=[]
 for E,a in connected_topologies(n).items():
  if n-len(set(x for e in E for x in e))+1==3 and not bridges(E):
   B=bins(E);R.append((prod(total(tuple(b))for b in B),E,B))
 R.sort()
 for i,(raw,E,B) in enumerate(R):
  if i not in list(map(int,sys.argv[2:])):continue
  P=1+max(bound(norm(E[:j]+E[j+1:]))for j in range(len(E)));L=51-2*(7-n)-(7-n)*P;assert L>P-1
  A,sym=coreboxes(n,E,B,L);A.sort()
  with open(f'incidence-core-large-n{n}-{i}.txt','w')as f:
   print(n,L,len(A),file=f)
   for raw,g,s,base,b,Z in A:
    print(raw,g,s&((1<<64)-1),s>>64,len(b),file=f)
    print(*base,*([0]*(14-2*n)),file=f)
    for e,z in zip(b,Z):print(e,len(z),*z,file=f)
  print(n,i,'target',L,'sym',sym,'boxes',len(A),'raw sum',sum(a[0]for a in A),'max',max((a[0]for a in A),default=0),flush=True)
