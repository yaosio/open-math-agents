"""Exact local+global obstruction for E3=776 R12 p=(5^7),
F2=60,F3=18. For pair f=2+3e, sum e=6. Triple Parseval gives
f_T=9r_T−3Σe, hence f_T/3 >= (-Σe)%3. Composition DFS checks
all distributions; only one e6 or two e3 survive. Each special pair
with two ordinary edges makes f_T=0 impossible by inverse Fourier."""
from itertools import combinations,product
from collections import Counter
E=list(combinations(range(7),2));EI={e:i for i,e in enumerate(E)}
T=[tuple(EI[e] for e in combinations(t,2)) for t in combinations(range(7),3)]
inc=[[i for i,t in enumerate(T) if j in t] for j in range(21)]
x=[0]*21;v=[0]*35;hist=Counter();leaves=0
def dfs(lo,n):
 global leaves
 if not n:
  leaves+=1
  if sum((-z)%3 for z in v)<=6:hist[tuple(sorted((a for a in x if a),reverse=True))]+=1
  return
 for j in range(lo,21):
  x[j]+=1
  for i in inc[j]:v[i]+=1
  dfs(j,n-1)
  for i in inc[j]:v[i]-=1
  x[j]-=1
dfs(0,6)
assert leaves==230230 and hist=={(6,):21,(3,3):210},(leaves,hist)
print('verified edge excess compositions',leaves,'survivors',dict(hist))
N=(36,32,32)
def tables(f):
 out=[]
 s=(10068+6*f)//9;assert 9*s==10068+6*f
 for a,b,c,d in product(range(4,20),repeat=4):
  x=(a,b,36-a-b,c,d,32-c-d,36-a-c,32-b-d,32-(36-a-c)-(32-b-d))
  if min(x)<0 or sum(z*z for z in x)!=s:continue
  assert sum(x[2::3])==32;out.append(x)
 return out
# For f<=20 total sq<=1132, minimum real Jensen sum1114 2/3,
# row deviation at most sqrt(18)<5, so all free entries in [4,19].
A=tables(2);B=tables(11);C=tables(20)
assert (len(A),len(B),len(C))==(5,16,32)
h=[2,-1,-1]
for f,L in [(11,B),(20,C)]:
 n=0
 for X,Y,Z in product(L,A,A):
  ok=True
  for i,j,k in product(range(3),repeat=3):
   z=9*(X[3*i+j]+Y[3*i+k]+Z[3*j+k])-3*(N[i]+N[j]+N[k])+100+h[i]*h[j]*h[k]
   if z%27 or not 0<=z<=216:ok=False;break
  if ok:n+=1
 assert n==0
 print('verified',f,'edge with two f2 edges: no F3=0 array among',len(L)*len(A)*len(A))
print('VERIFIED R12 contradiction: at least4 positive multiples of9, total F3=18 allows at most2')
