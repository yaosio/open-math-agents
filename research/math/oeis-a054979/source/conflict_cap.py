from cap_experiment import *
from itertools import combinations,product
from collections import defaultdict
def factor(n):
 r={}
 while n>1:
  p=2
  while p*p<=n and n%p:p+=1
  if p*p>n:p=n
  a=0
  while n%p==0:n//=p;a+=1
  r[p]=a
 return r
def opts(p,t):
 l=F(t+1,t)
 a=[(0,1+F(1,p**3*(p-1))), (3,(1+F(1,p*p))/l)]
 if p%3==1:
  a.append((2,(1+F(1,p))/l**v2(p+1)))
  a.append((6,(1+F(1,p**3)+F(1,p**4)+F(1,p**5))/l**v2(1+p+p*p+p**5)))
 if p%3==2:a.append((4,1+F(1,p*p)+F(1,p**3)))
 return {x:y for x,y in a if x==0 or y>a[0][1]}
def build(t):
 ps=primes(t)
 D={p:opts(p,t) for p in ps}
 V={p:ds for p,ds in D.items() if len(ds)>1}
 inc=defaultdict(list)
 for p,ds in V.items():
  for a in ds:
   if a==0:continue
   v={2:p+1,3:p*p+1,4:p**3+p+1,6:1+p+p*p+p**5}[a]
   # S(p,a)/p; for a=4 p+p²+p⁴ => 1+p+p³
   for q in V:
    if q==p or v%q:continue
    e=0
    z=v
    while z%q==0:z//=q;e+=1
    inc[q].append((p,a,e))
 forbidden=[]
 for q,L in inc.items():
  for b in V[q]:
   if b==0:continue
   # if incoming exponent >= b then must be incompatible
   for p,a,e in L:
    if e>=b:forbidden.append(((p,a),(q,b)))
   # for b=2, two incoming sources already conflict
   for (p,a,e),(r,c,f) in combinations(L,2):
    if p!=r and e<b and f<b and e+f>=b:
     forbidden.append(((p,a),(r,c),(q,b)))
 return D,V,forbidden
def run(t):
 D,V,fs=build(t)
 adj={p:set() for p in V}
 for f in fs:
  for (p,a),(q,b) in combinations(f,2):adj[p].add(q);adj[q].add(p)
 comps=[]; todo=set(V)
 while todo:
  c={todo.pop()}; q=list(c)
  while q:
   p=q.pop()
   for j in adj[p]&todo:todo.remove(j);c.add(j);q.append(j)
  comps.append(c)
 print('t',t,'V',len(V),'clauses',len(fs),'comps',sorted([len(c) for c in comps if len(c)>1],reverse=True),flush=True)
 return D,V,fs,comps
if __name__=='__main__':
 for t in [2000,2500,2700,3000,3500,4000,5000]:run(t)
def solve(t):
 D,V,fs,comps=run(t)
 maxv={p:max(d.values()) for p,d in D.items()}
 clauses=[]
 for f in fs:
  r=max(max(v for b,v in D[p].items() if a!=b)/maxv[p] for p,a in f)
  if r<1:clauses.append((r,f))
 clauses.sort()
 used=set(); groups=[]
 for r,f in clauses:
  pset={p for p,a in f}
  if not (pset&used):
   used|=pset;groups.append((r,f))
 cap=F(1)
 for p,v in maxv.items():cap*=v
 for r,f in groups:cap*=r
 cap*=F(2*(t-1),2*(t-1)-1)*(1+F(1,2**114))
 a=int(log(2/float(cap))/log1p(1/t))
 print('bound',a,'disjoint clauses',len(groups),'cap',float(cap),flush=True)
 return a,groups,cap
