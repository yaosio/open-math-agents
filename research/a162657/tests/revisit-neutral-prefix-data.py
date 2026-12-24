"""For remaining adversarial high-carry cases, test a neutral-to-source
squarefree funded forest from primes <=50000 using modular arithmetic
rather than huge geometric sums. Positive rows meet the exact general
source_bank_repair ledger; negative rows only mean this bounded root
selection/forest failed. Source credit may be nonzero at receiver."""
import csv,collections,math
from functools import lru_cache
from sympy import primerange,factorint
P=list(map(int,primerange(3,50001)))
def v(n,p):
 k=0
 while n and n%p==0:n//=p;k+=1
 return k
def ret(x,r):
 if x%r==1:return r
 d=1;y=x%r
 while y!=1:d+=1;y=y*x%r
 return d
@lru_cache(None)
def primes_next(r):return tuple(int(s) for s in factorint(r+1))
@lru_cache(None)
def roots(q,B,p):
 out=set()
 for r in P:
  if r in (p,q) or (r+1)%q==0:continue
  if q%r==1:
   if B%r==0:out.add(r)
  elif pow(q,B%(r-1),r)==1:out.add(r)
 return frozenset(out)
def closure(q,p,R):
 T=set();seq=[];todo=sorted(R)
 for r in todo:
  if r in T or r in (2,p,q) or (r+1)%q==0:continue
  T.add(r);seq.append(r);todo.extend(primes_next(r))
 return seq
def try_source(p,q,a,b,fp,e):
 B=b+1;R=closure(q,p,roots(q,B,p))
 C=0;z=0;used=[]
 if B%2==0:z+=v(q+1,2)+v(B,2)-1
 # The initial residual p compensation plus any prefix may already
 # steer the p-row with no binary helper at all. Greedy full closure
 # unnecessarily discards this choice.
 for r in R:
  used.append(r);C+=v(r+1,p);z+=v(r+1,2)
  if (a+fp+C+1)%e:return 1,len(used),C,z,sorted(used)
 # Otherwise all tested prefixes lie in the same blocked residue.
 for L in range(1,z+2):
  G=(1<<L)-1
  if G%q==0:continue
  j=v(G,p)
  if (a+fp+C+j+1)%e==0:continue
  return L,len(R),C,z,sorted(R)
 return None
rows=list(csv.DictReader(open('revisit-high-carry-data.csv')))
cov=list(csv.DictReader(open('revisit-high-carry-repair-coverage.csv')))
prev={(int(r["p"]),int(r["q"]),int(r["k"]),int(r["l"])) for r in csv.DictReader(open("revisit-neutral-forest-data.csv"))}
cnt=collections.Counter();results=[]
for r,c in zip(rows,cov):
 if c['parity_extension']=='True':continue
 if (int(r['p']),int(r['q']),int(r['k']),int(r['l'])) in prev:continue
 p,q,d,e,C,D,k,l,a,b,fp,gq=map(int,[r[x] for x in ('p','q','d','e','C','D','k','l','a','b','initial_p_credit','initial_q_credit')])
 A=try_source(p,q,a,b,fp,e);B=try_source(q,p,b,a,gq,d)
 cnt[bool(A),bool(B)]+=1
 if A or B:
  direction='q->p' if A else 'p->q';h=A or B
  results.append((p,q,k,l,direction,*h[:4],';'.join(map(str,h[4]))))
with open('revisit-neutral-prefix-data.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','k','l','direction','binary_length','forest_rank','receiver_credit','binary_budget','forest']);w.writerows(results)
print('remaining outcomes',cnt,'positive certificates',len(results));print('first positives',results[:5])
