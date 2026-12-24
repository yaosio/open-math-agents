"""Adaptive charged-row search: choose candidate base FROM
actual pooled stock, then derive its minimum exponent from exact
return gate, rather than setting a base/exponent cutoff.
Other helper rows remain squarefree neutral; all debts exact."""
from pathlib import Path
exec((Path(__file__).parent/'revisit-lowcarry-twosource.py').read_text().split('out=[];remaining=[]')[0].split('def try_pair')[0])
P=list(map(int,primerange(3,100001)))
@lru_cache(None)
def order(s,p):
 if s%p==1:return p
 d=1;x=s%p
 while x!=1:d+=1;x=x*s%p
 return d
def close(p,q,base,R):
 C=set();todo=list(R)
 for r in todo:
  if r in C or r in (2,p,q,base) or (r+1)%p==0 or (r+1)%q==0:continue
  C.add(r);todo.extend(fac(r+1))
 return C
def try_adaptive(p,q,a,b):
 # Canonical candidate shifts with exact total auxiliary credit one.
 for u,w in ((1,0),(2,0),(1,1),(0,1),(1,2)):
  x=a+u;y=b+w;J=u-credit(q,y+1,p);K=w-credit(p,x+1,q)
  if J+K!=1 or min(J,K)<0:continue
  t=p if J else q;other=q if J else p
  F=g(p,x+1)*g(q,y+1);S=(roots(p,x+1)|roots(q,y+1))-{p,q,2}
  R=closure(p,q,S);budget=v(F,2)+sum(v(s+1,2) for s in R)
  for L in range(1,budget+21):
   if credit(2,L,p) or credit(2,L,q):continue
   B=roots(2,L);N=closure(p,q,R|B);Z=v(F,2)+sum(v(s+1,2) for s in N)
   if L>Z+10:continue
   pool=(S|B|N|{r for s in N for r in fac(s+1)})-{2,p,q}
   for s in sorted(pool):
    f=order(s,t)-1
    if f<1:continue
    # Exact budget before adding a new charged row or its descendants.
    available=v(F,s)+credit(2,L,s)+sum(v(r+1,s) for r in N)
    # A pruning heuristic only: at most one extra cycle credit is tested
    # by adding descendants of the charged row. No global negative claim.
    if f>available+4:continue
    Q=g(s,f+1)
    if v(Q,t)!=1 or Q%other==0:continue
    U=roots(s,f+1) if f>1 else set(fac(Q))
    T=close(p,q,s,N|U)
    if L-1>v(F,2)+v(Q,2)+sum(v(r+1,2) for r in T):continue
    W=F*g(2,L)*Q*math.prod(r+1 for r in T)
    if W%(s**f*math.prod(T)):continue
    return x,y,L,s,f,tuple(sorted(T))
 return None
out=[];rem=[]
for r in csv.DictReader(open('revisit-adversarial-dyadic-powered-residual.csv')):
 p,q,a,b=map(int,[r[k] for k in ('p','q','a','b')])
 Z=try_adaptive(p,q,a,b)
 if Z:out.append((p,q,a,b,*Z[:5],';'.join(map(str,Z[5]))))
 else:rem.append((p,q,a,b))
 print(p,q,bool(Z),flush=True)
with open('revisit-adversarial-stock-adaptive.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','a','b','x','y','binary_length','powered_base','powered_exponent','bank']);w.writerows(out)
with open('revisit-adversarial-stock-adaptive-residual.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','a','b']);w.writerows(rem)
print('adaptive successes',len(out),'remaining',len(rem))
