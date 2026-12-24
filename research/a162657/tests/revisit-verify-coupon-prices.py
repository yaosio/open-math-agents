"""Independent exact certificate check for explicit two-coupon thresholds."""
import csv,ast,math
def prime(n):return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))
def v(n,p):
 t=0
 while n%p==0:n//=p;t+=1
 return t
def G(s,L):return sum(s**i for i in range(L))
rows=list(csv.DictReader(open('revisit-binary-coupon-price.csv')))
for r in rows:
 p,K=int(r['p']),int(r['threshold']);assert prime(p) and p>=3
 ns=[]
 for i in (1,2):
  L,I,E=map(int,[r[f'L{i}'],r[f'I{i}'],r[f'E{i}']]);H=ast.literal_eval(r[f'H{i}'])
  assert L>=1 and I+E<=K and all(prime(q) and q not in (2,p) and f>=1 and q<=p**(I+1) for q,f in H)
  assert len({q for q,f in H})==len(H)
  S=math.prod(G(q,f+1) for q,f in H);M=math.prod(q**f for q,f in H);N=G(2,L)*S
  assert N%M==0 and L-1<=E+v(S,2) and v(N,p)==1
  ns.append(N)
 g=math.gcd(*ns)
 for t in range(2,p+1):
  while g%t==0:g//=t
 assert g==1
print('verified explicit uniform threshold pairs',len(rows))
