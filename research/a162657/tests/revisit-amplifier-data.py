"""Test alternate powered helper bases on unresolved high-carry sample.
Neutral-to-source squarefree forest is acquired without the chosen
helper base, then the available stock at that base pays its power.
All positives satisfy exact source-ledger criterion; negatives not proofs.
"""
import csv,collections,math
from functools import lru_cache
from sympy import primerange,factorint
P=list(map(int,primerange(3,50001)));bases=[2]+list(map(int,primerange(3,101)))
def v(n,p):
 k=0
 while n and n%p==0:n//=p;k+=1
 return k
@lru_cache(None)
def nextpr(r):return tuple(int(s) for s in factorint(r+1))
@lru_cache(None)
def roots(q,B,p):
 out=set()
 for r in P:
  if r in (p,q) or (r+1)%q==0:continue
  if q%r==1:
   if B%r==0:out.add(r)
  elif pow(q,B%(r-1),r)==1:out.add(r)
 return frozenset(out)
def closure(q,p,R,s):
 T=set();todo=sorted(R)
 for r in todo:
  if r in T or r in (2,p,q,s) or (r+1)%q==0:continue
  T.add(r);todo.extend(nextpr(r))
 return T
@lru_cache(None)
def gate(p,r):
 if p%r==1:return r,0
 d=1;x=p%r
 while x!=1:d+=1;x=x*p%r
 return d,v(p**d-1,r)
def credit(p,B,r):
 if r==2:
  return 0 if B%2 else v(p+1,2)+v(B,2)-1
 d,C=gate(p,r)
 return (v(B,r) if C==0 else C+v(B//d,r)) if B%d==0 else 0
def try_source(p,q,a,b,fp,e):
 B=b+1;R=closure(q,p,roots(q,B,p),0)
 C=sum(v(r+1,p) for r in R);z=credit(q,B,2)+sum(v(r+1,2) for r in R)
 for s in sorted(R):
  if s>200:continue
  surplus=credit(q,B,s)+sum(v(r+1,s) for r in R)-1
  # Increase exponent 1 by an even multiple. G_s(2)|G_s(2+d)
  # so all prior donor credit remains available.
  for d in range(2,surplus+1,2):
   ratio=((s**(d+2)-1)//(s-1))//(s+1)
   if ratio%q==0:continue
   J=C+v(ratio,p);Z=z+v(ratio,2)
   for L in range(1,Z+2):
    if credit(2,L,q):continue
    j=credit(2,L,p)
    if (a+fp+J+j+1)%e==0:continue
    return s,d,L,len(R),J,Z,sorted(R)
 return None
rows=list(csv.DictReader(open('revisit-high-carry-data.csv')))
cov=list(csv.DictReader(open('revisit-high-carry-repair-coverage.csv')))
prev={(int(r['p']),int(r['q']),int(r['k']),int(r['l'])) for r in csv.DictReader(open('revisit-neutral-forest-data.csv'))}
alt={(int(r["p"]),int(r["q"]),int(r["k"]),int(r["l"])) for r in csv.DictReader(open("revisit-alternate-base-data.csv"))}
cnt=collections.Counter();results=[]
for r,c in zip(rows,cov):
 if c['parity_extension']=='True' or (int(r['p']),int(r['q']),int(r['k']),int(r['l'])) in prev or (int(r['p']),int(r['q']),int(r['k']),int(r['l'])) in alt:continue
 p,q,d,e,k,l,a,b,fp,gq=map(int,[r[x] for x in ('p','q','d','e','k','l','a','b','initial_p_credit','initial_q_credit')])
 A=try_source(p,q,a,b,fp,e);B=try_source(q,p,b,a,gq,d)
 cnt[bool(A),bool(B)]+=1
 if A or B:
  direction='q->p' if A else 'p->q';h=A or B
  results.append((p,q,k,l,direction,*h[:6],';'.join(map(str,h[6]))))
with open('revisit-amplifier-data.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','k','l','direction','helper_base','increment','binary_length','forest_rank','receiver_credit','binary_budget','forest']);w.writerows(results)
print('outcomes',cnt,'positive certificates',len(results));print('helper bases',collections.Counter(r[5] for r in results));print('first positive examples',results[:10])
