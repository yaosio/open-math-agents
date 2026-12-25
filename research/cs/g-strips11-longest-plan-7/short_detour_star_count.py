"""Exact conditional failure bounds for 7-move repairs around a fixed edge.
Partition false-guard-selected helpers into disjoint stars: a selected helper
j can borrow any one of its assigned unselected auxiliaries, keeping target
bit monotone. Auxiliary pairs share j rows, so condition on those two full
guard functions before multiplying independent auxiliary-row outcomes."""
from fractions import Fraction
from itertools import product
from math import comb,prod
F=730;weights=[16]*9+[586]
def reach(rows,bit,rev):
 E=[[]for _ in range(4)]
 for u in range(4):
  for j in range(2):
   e=2*j+1-(u>>j&1);q=rows[e]
   en=q==9 or (q%3 and q%3-1==bit) or (q//3 and q//3-1==(u>>(1-j)&1))
   if en:
    v=u^(1<<j)
    if rev:E[v].append(u)
    else:E[u].append(v)
 seen=1;Q=[0]
 for u in Q:
  for v in E[u]:
   if not seen>>v&1:seen|=1<<v;Q.append(v)
 return seen
f=[[0]*10 for _ in range(10)]
for a,b,c,d in product(range(10),repeat=4):
 rows=(a,b,c,d);R=reach(rows,0,False)&reach(rows,1,True)
 if not(R&0b1010):f[a][b]+=weights[c]*weights[d] # selected helper 0 (+j)
# Coordinates guarding the selected helper: target i at position0, five auxiliaries1..5.
proj=[]
for z in range(730):
 row=[]
 for k in range(1,6):
  if z==729:row.append(9);continue
  d=[z//3**s%3 for s in range(6)]
  row.append(9 if any(d[s]==1 for s in range(1,6)if s!=k) else d[0]+3*d[k])
 proj.append(row)
acc=[0]*6
for a,b in product(proj,repeat=2):
 z=1
 for m in range(1,6):
  z*=f[a[m-1]][b[m-1]];acc[m]+=z
p=Fraction(666,F);q=[1-p*p]+[Fraction(acc[m],F**(2+2*m))for m in range(1,6)]
print('star failure by auxiliary count',[(i,float(x),str(x))for i,x in enumerate(q)])
def comps(n,k):
 if k==1:yield(n,);return
 for j in range(n+1):
  for t in comps(n-j,k-1):yield(j,)+t
bound=0
for k in range(1,7):
 choices=[(prod(q[m]for m in t),t)for t in comps(6-k,k)]
 b,t=min(choices);bound+=comb(6,k)*b/F
 print('selected',k,'optimal auxiliary partition',t,'conditional failure upper',float(b),flush=True)
print('nonempty edge repair failure upper',bound,float(bound))
for g in (1,3,5,7):print('weight',g,'rigorous graph exclusion',float(1-g*bound),1-g*bound)
