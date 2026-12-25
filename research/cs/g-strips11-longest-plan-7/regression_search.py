"""Exact backward STRIPS search on partial literal requirements.
Regress a required effect by removing it and adding its condition unless
inconsistent. Goal is reached when requirements contain only initial literals.
Subset dominance: a previously reached subset at no greater regression depth
dominates all supersets, because satisfying a subset is easier. Supports
arbitrary partial goal; compared to independent forward BFS.
"""
import random,time,collections
from rank_sat import BASE
def forward(n,A,mask,bits):
 q=collections.deque([0]);D={0:0};ex=0
 while q:
  u=q.popleft();ex+=1
  if u&mask==bits:return D[u],ex,len(D)
  for p,e in A:
   if(u>>(p//2)&1)==p%2:
    v=(u&~(1<<(e//2)))|((e%2)<<(e//2))
    if v not in D:D[v]=D[u]+1;q.append(v)
 return None,ex,len(D)
def regress(n,A,mask,bits,dominate=True):
 R=sum(1<<(2*i+(bits>>i&1))for i in range(n)if mask>>i&1)
 positives=sum(1<<(2*i+1)for i in range(n));rules=[[]for _ in range(2*n)]
 for p,e in A:
  if p!=e:rules[e].append((1<<p,1<<(p^1)))
 q=collections.deque([R]);D={R:0};ex=0;pruned=0
 while q:
  u=q.popleft();ex+=1
  if not u&positives:return D[u],ex,len(D),pruned
  d=D[u]+1;left=u
  while left:
   bit=left&-left;left^=bit;e=bit.bit_length()-1;v0=u^bit
   for pb,op in rules[e]:
    if v0&op:continue
    v=v0|pb
    if v in D:continue
    if dominate:
     z=v
     while True:
      z=(z-1)&v
      if z in D and D[z]<=d:pruned+=1;break
      if z==0:break
     if z in D and D[z]<=d:continue
    D[v]=d;q.append(v)
 return None,ex,len(D),pruned
if __name__=='__main__':
 rng=random.Random(39)
 print('paper goal105',forward(7,BASE,127,105),regress(7,BASE,127,105,False),regress(7,BASE,127,105),flush=True)
 for n,k,num in [(7,7,200),(10,10,100),(12,2,80),(12,4,80)]:
  U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e];fs=rs=raw=pr=0;tf=tr=0.;valid=0
  for _ in range(num):
   A={a for a in U if rng.random()<rng.uniform(.03,.16)};mask=sum(1<<i for i in rng.sample(range(n),k));bits=rng.randrange(1<<n)&mask
   t=time.perf_counter();f=forward(n,A,mask,bits);tf+=time.perf_counter()-t;t=time.perf_counter();r=regress(n,A,mask,bits);tr+=time.perf_counter()-t
   assert f[0]==r[0],(n,A,mask,bits,f,r)
   fs+=f[1];rs+=r[1];pr+=r[3];valid+=f[0]is not None
   if n<=7:rr=regress(n,A,mask,bits,False);assert rr[0]==f[0];raw+=rr[1]
  print('n',n,'goalbits',k,'tasks',num,'reachable',valid,'forward expansions',fs,'regression expansions',rs,'raw regression',raw,'dominance rejected',pr,'seconds forward/backward',round(tf,3),round(tr,3),flush=True)
