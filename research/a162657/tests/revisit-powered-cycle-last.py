"""Try fully coupled powered helper in the remaining test case.
All debt evaluated simultaneously, not constrained by acquisition order.
"""
from pathlib import Path
exec((Path(__file__).parent/'revisit-amplifier-data.py').read_text().split('rows=list(csv.DictReader')[0])
P2=P;P=list(map(int,primerange(3,1000001)))
@lru_cache(None)
def broots(L):return frozenset(r for r in P2 if pow(2,L%(r-1),r)==1)
def try_source(p,q,a,b,fp,e):
 B=b+1;K=v(B,p);D=B//p**K
 if p%q in (1,q-1) or pow(q,D,p)!=1:return None
 R=closure(q,p,roots(q,B,p),0)
 C=sum(v(r+1,p) for r in R);Z=credit(q,B,2)+sum(v(r+1,2) for r in R)
 for L in range(2,Z+K+151):
  if credit(2,L,q):continue
  T=closure(q,p,broots(L),0)-R
  U=R|T
  for s in sorted(U):
   if s>200:continue
   surplus=credit(q,B,s)+credit(2,L,s)+sum(v(r+1,s) for r in U)-1
   for d in range(2,surplus+1,2):
    ratio=(s**(d+2)-1)//(s-1)//(s+1)
    if ratio%q==0:continue
    W=closure(q,p,[r for r in P2 if ratio%r==0],0)-U
    N=U|W
    I=0
    while p**(I+1)<=max(N,default=1)-1:I+=1
    if K<I:continue
    E=K-I
    budget=credit(q,B,2)+sum(v(t+1,2) for t in N)+v(ratio,2)+E
    if L-1>budget:continue
    J=fp+credit(2,L,p)+sum(v(t+1,p) for t in N)+v(ratio,p)
    if (a+J+1)%e==0:continue
    # Exact independent simultaneous accounting, no double-counting.
    if not all(credit(q,B,r)+credit(2,L,r)+sum(v(t+1,r) for t in N)+v(ratio,r)>=1+(d if r==s else 0) for r in N):continue
    return s,d,I,E,L,J,budget,sorted(N)
 return None
r=next(r for r in csv.DictReader(open('revisit-high-carry-data.csv')) if (r['p'],r['q'],r['k'],r['l'])==('59','137','15','28'))
p,q,d,e,k,l,a,b,fp,gq=map(int,[r[x] for x in ('p','q','d','e','k','l','a','b','initial_p_credit','initial_q_credit')])
A=try_source(p,q,a,b,fp,e);B=try_source(q,p,b,a,gq,d)
print('last',A,B)
if A or B:
 H=A or B
 with open('revisit-powered-cycle-last.csv','w',newline='') as f:
  w=csv.writer(f);w.writerow(['p','q','k','l','direction','upgrade_base','increment','offset','extra_layers','binary_length','receiver_credit','binary_budget','forest']);w.writerow([p,q,k,l,'q->p' if A else 'p->q',*H[:7],';'.join(map(str,H[7]))])
