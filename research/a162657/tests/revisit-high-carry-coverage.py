"""Evaluate *theorem hypotheses*, not searches for witnesses.
The input is the exact adversarial data from revisit-high-carry-data.py.
Each accepted row is covered by the general Lean source-layer repair
theorems, regardless of size of the target exponents.
"""
import csv,collections
def v(n,p):
 e=0
 while n and n%p==0:n//=p;e+=1
 return e
def order(p,q):
 x=p%q;k=1
 while x!=1:x=x*p%q;k+=1
 return k
def tau(n):
 c=0;i=1
 while i*i<=n:
  if n%i==0:c+=1+(i*i!=n)
  i+=1
 return c
cache={}
def repair(p,q,a,b,fp,e,extra=False,parity=False):
 if (p,q) not in cache:
  T=order(2,p);Q=order(2,q);J=v(2**T-1,p);cache[p,q]=(T,Q,J)
 T,Q,J=cache[p,q]
 if not (q%4==3 or parity and q%4==1 and p%4==3 and (q+1)%p==0) or (b+1)%2:return None
 kp=v(b+1,p);m=(b+1)//2**v(b+1,2)//p**kp
 count=kp*(tau(m) if extra and q%4==3 else 1)
 for L,j in [(T,J),(T*p,J+1)]:
  if L%Q and (a+fp+j+1)%e and count>=L-1:return L
 return None
rows=list(csv.DictReader(open('revisit-high-carry-data.csv')))
counts=collections.Counter();out=[]
for R in rows:
 p,q,d,e,C,D,k,l,a,b,fp,gq=map(int,[R[x] for x in ('p','q','d','e','C','D','k','l','a','b','initial_p_credit','initial_q_credit')])
 old=bool(repair(p,q,a,b,fp,e) or repair(q,p,b,a,gq,d))
 r1=repair(p,q,a,b,fp,e,True);r2=repair(q,p,b,a,gq,d,True)
 new=bool(r1 or r2)
 r3=repair(p,q,a,b,fp,e,True,True);r4=repair(q,p,b,a,gq,d,True,True)
 par=bool(r3 or r4)
 counts[old,new,par]+=1
 out.append((p,q,k,l,r3 or 0,r4 or 0,old,new,par))
print(counts)
with open('revisit-high-carry-repair-coverage.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','k','l','q_source_binary_length','p_source_binary_length','initial','all_layers','parity_extension']);w.writerows(out)
