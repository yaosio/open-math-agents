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
 B=b+1;R0=roots(q,B,p)
 for s in bases:
  if s in (p,q):continue
  R=closure(q,p,R0,s)
  c=sum(v(r+1,p) for r in R)
  z=credit(q,B,s)+sum(v(r+1,s) for r in R)
  for L in range(2,z+2):
   if credit(s,L,q):continue
   j=credit(s,L,p)
   if (a+fp+c+j+1)%e==0:continue
   return s,L,len(R),c,z,sorted(R)
 return None
rows=list(csv.DictReader(open('revisit-high-carry-data.csv')))
cov=list(csv.DictReader(open('revisit-high-carry-repair-coverage.csv')))
prev={(int(r['p']),int(r['q']),int(r['k']),int(r['l'])) for r in csv.DictReader(open('revisit-neutral-forest-data.csv'))}
cnt=collections.Counter();results=[]
for r,c in zip(rows,cov):
 if c['parity_extension']=='True' or (int(r['p']),int(r['q']),int(r['k']),int(r['l'])) in prev:continue
 p,q,d,e,k,l,a,b,fp,gq=map(int,[r[x] for x in ('p','q','d','e','k','l','a','b','initial_p_credit','initial_q_credit')])
 A=try_source(p,q,a,b,fp,e);B=try_source(q,p,b,a,gq,d)
 cnt[bool(A),bool(B)]+=1
 if A or B:
  direction='q->p' if A else 'p->q';h=A or B
  results.append((p,q,k,l,direction,*h[:5],';'.join(map(str,h[5]))))
with open('revisit-alternate-base-data.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','k','l','direction','helper_base','helper_length','forest_rank','receiver_credit','base_budget','forest']);w.writerows(results)
print('outcomes',cnt,'positive certificates',len(results));print('helper bases',collections.Counter(r[5] for r in results));print('first positive examples',results[:10])
