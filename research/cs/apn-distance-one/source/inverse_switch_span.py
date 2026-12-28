# Test the general parity-span conjecture beyond quadratic and even n.
from itertools import combinations
from collections import Counter
import sys
n=int(sys.argv[1]);poly={5:0x25,7:0x83,9:0x211}[n];q=1<<n
E=[];L={};x=1
for i in range(q-1):
 assert x not in L
 L[x]=i;E.append(x);x<<=1
 if x&q:x^=poly
assert x==1
F=[0]+[E[(-L[x])%(q-1)] for x in range(1,q)]
assert all(len({F[x]^F[x^d] for x in range(q)})==q//2 for d in range(1,q))
planes=[[] for _ in range(q)]; inc=[[0]*q for _ in range(q)]; cnt=[[0]*q for _ in range(q)]
for a,b,c in combinations(range(q),3):
 x=a^b^c
 if x<c:continue
 s=F[a]^F[b]^F[c]^F[x];assert s
 p=(1<<a)|(1<<b)|(1<<c)|(1<<x);planes[s].append(p)
 for y in (a,b,c,x):inc[y][s]^=p;cnt[y][s]+=1
print('n',n,'planes',sum(map(len,planes)),'histogram',Counter(cnt[a][c] for a in range(q) for c in range(1,q)),flush=True)
def rem(x,B):
 while x:
  i=x.bit_length()-1
  if i not in B:return x
  x^=B[i]
 return 0
# multiplicative scaling on inverse acts transitively on d, so only d=1
d=1
B={}
for p in planes[d]:
 y=rem(p,B)
 if y:B[y.bit_length()-1]=y
print('rank d=1',len(B),'minimum switching nullity',2*n,flush=True)
for a in range(q):
 for c in range(1,q):
  if c!=d and c<(c^d):
   R=inc[a][c]^inc[a][c^d]
   if rem(R,B):
    # Solve homogeneous d-plane equations and find h with h·R=1.
    rows={**B};v=rem(R,B);idx=v.bit_length()-1;rows[idx]=v
    h=0
    for p in sorted(rows):
     want=(p==idx)^((h&rows[p]).bit_count()%2)
     if want:h|=1<<p
    assert all((h&p).bit_count()%2==0 for p in planes[d])
    assert (h&R).bit_count()%2==1
    G=[F[x]^((h>>x)&1) for x in range(q)]
    assert all(len({G[x]^G[x^y] for x in range(q)})==q//2 for y in range(1,q))
    def mult(H,a,c):
     return sum(H[a]^H[x]^H[y]^H[a^x^y]==c
                for x,y in combinations([i for i in range(q) if i!=a],2))//3
    m0,m1=mult(F,a,c),mult(G,a,c)
    assert (m0^m1)&1
    print('PARITY COUNTEREXAMPLE',a,c,'switchmask',h,'weight',h.bit_count(),'multiplicities',m0,m1);sys.exit()
print('All parity-span conditions valid')
