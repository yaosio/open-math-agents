# For T=21, Z all cycles (no isolated vertices) and B normalized row/column sums2.
# B normal, skew part is oriented disjoint cycles. S symmetric commutes with shifts,
# and on primitive l-th root Fourier space S²=(2cos(2π/l)+1)^2+16.
# Real-field norms exclude odd multiplicity for all l>=4.
from collections import Counter
from itertools import product
from math import isqrt,gcd
import sympy as sp
x=sp.symbols('x')
norms={}
for l in range(3,22):
 p=sp.minimal_polynomial(2*sp.cos(2*sp.pi/l),x)
 N=int(sp.resultant(p,(x+1)**2+16,x));norms[l]=N
 print('length',l,'norm',N,'square',isqrt(N)**2==N)
def partitions(n,m=3):
 if not n:yield [];return
 for k in range(m,n+1):
  for a in partitions(n-k,k):yield [k]+a
parts=[a for a in partitions(21)if all(isqrt(norms[l])**2==norms[l] or sum(v%l==0 for v in a)%2==0 for l in range(3,max(a)+1))]
print('surviving partitions',parts)
# On component constants, R_ij is row sum over cycle j. Intertwining cyclic
# shifts makes R_ij = (l_j/gcd(l_i,l_j))*sum of gcd signs.
# R_ii is symmetric circulant with zero self and neighboring cycle entries.
# R²=25I-1*lengths^T; R1=2. Enumerate just rows using diagonal square equation
# and row sums; then join rows by a_i R_ij=a_j R_ji and all cross equations.
def diagvals(l):
 k=(l-3)//2;vals=[2*s for s in range(-k,k+1,2)]
 if l%2==0:vals=[v+b for v in vals for b in (-1,1)]
 # l even has (l-4)/2 paired distances and one opposite.
 return sorted(set(vals))
def options(a,i):
 l=a[i];choices=[]
 for j,L in enumerate(a):
  if i==j:choices.append(diagvals(l));continue
  g=gcd(l,L);choices.append([L//g*s for s in range(-g,g+1,2)])
 rows=[]
 def dfs(j,row,total,norm):
  if norm>25-l:return
  if j==len(a):
   if total==2 and norm==25-l:rows.append(tuple(row))
   return
  for v in choices[j]:
   # R_ijR_ji=l_i/l_j*R_ij², exact divisibility
   z=l*v*v;assert z%a[j]==0
   dfs(j+1,row+[v],total+v,norm+z//a[j])
 dfs(0,[],0,0);return rows
def solve(a):
 cand=[options(a,i)for i in range(len(a))];order=sorted(range(len(a)),key=lambda i:len(cand[i]));selected={};nodes=0;sol=[]
 def dfs(k):
  nonlocal nodes
  nodes+=1
  if k==len(a):sol.append(selected.copy());return
  i=order[k]
  for r in cand[i]:
   if any(a[i]*r[j]!=a[j]*v[i]for j,v in selected.items()):continue
   # R²_ij=sum R_ikR_kj=sum R_ik*(l_j/l_k)*R_jk
   if any(sum(a[j]*r[t]*v[t]//a[t] for t in range(len(a)))!=-a[j]for j,v in selected.items()):continue
   selected[i]=r;dfs(k+1);selected.pop(i)
 dfs(0);return list(map(len,cand)),nodes,sol
for a in parts:
 counts,nodes,sol=solve(a);print('partition',a,'row counts',counts,'nodes',nodes,'solutions',len(sol))
 if sol:print('first',sol[0])
