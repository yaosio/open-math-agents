"""NEW adversarial family: q=2p-1 prime, p>151.
The initially activated source has G_q(2)=2p: stripping target
p leaves only one unit of binary stock, so simple high-layer
and one-way repair fail to apply. Both return offsets equal 1
are the hypotheses of the already Lean-proven canonical core.
Test the exact generalized two-source bank, not larger exponents."""
from pathlib import Path
exec((Path(__file__).parent/'revisit-lowcarry-twosource.py').read_text().split('out=[];remaining=[]')[0])
def prime(n):return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))
def order(r,s):
 x=r%s;t=1
 while x!=1:x=x*r%s;t+=1
 return t
rows=[]
for p in map(int,primerange(153,1001)):
 q=2*p-1
 if not prime(q):continue
 e=order(p,q)
 if e<3 or v(g(p,e),q)!=1:continue
 rows.append((p,q,e-2,1,e))
print('adversarial pairs',len(rows),flush=True)
out=[];remaining=[]
for p,q,a,b,e in rows:
 Z=try_pair(p,q,a,b)
 if Z:out.append((p,q,a,b,e,*Z[:3],';'.join(map(str,Z[3]))))
 else:remaining.append((p,q,a,b,e))
 print(p,q,'e',e,'squarefree-bank',bool(Z),flush=True)
with open('revisit-adversarial-dyadic-stock.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','a','b','gate','x','y','binary_length','bank']);w.writerows(out)
with open('revisit-adversarial-dyadic-stock-residual.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','a','b','gate']);w.writerows(remaining)
print('squarefree-bank covered',len(out),'remaining',len(remaining),flush=True)
