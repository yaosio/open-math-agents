"""Direct global existence model for size100 or105, with optional reported
Lyons cap70 and maximum37 assumptions. Necessary conditions, not solution.
All words are explicit 7-coordinate ternary words. No R upper restriction.
"""
import sys,json
from itertools import product,combinations
from collections import defaultdict
from math import comb
from cnf_counter import CNF
from binary_count import full,xor2,and2,ge,le
sys.setrecursionlimit(10000)
N=int(sys.argv[1]);assert N==100;out=sys.argv[2]
W=list(product(range(3),repeat=7));X={w:i+1 for i,w in enumerate(W)};C=CNF(len(W));occ={};B={}
C.add(X[(0,)*7])
# Select a largest triple fiber, WLOG first three coordinates zero;
# H>=5 entails a tail-distance-3 pair (length4 d4 cap3).
# Freely normalize its two words. Exceptional axis selected internally.
C.add(X[(0,0,0,1,1,1,0)])
# No distance 1/2 collision.
for w,x in X.items():
 for i in range(7):
  for a in range(w[i]+1,3):C.add(-x,-X[w[:i]+(a,)+w[i+1:]])
 for i,j in combinations(range(7),2):
  for a in range(w[i]+1,3):
   for b in range(3):
    if b==w[j]:continue
    z=list(w);z[i]=a;z[j]=b;C.add(-x,-X[tuple(z)])
def wsum(terms):
 B=[[]]
 for x,w in terms:
  if x==-C.true:continue
  i=0
  while w:
   if i>=len(B):B.append([])
   if w&1:B[i].append(x)
   w>>=1;i+=1
 i=0
 while i<len(B):
  while len(B[i])>2:
   a,b,c=B[i][-3:];B[i][-3:]=[];s,z=full(C,a,b,c);B[i].append(s)
   if i+1==len(B):B.append([])
   B[i+1].append(z)
  i+=1
 out=[];carry=None
 for row in B:
  rr=list(row)+([carry] if carry is not None else [])
  if len(rr)==3:s,carry=full(C,*rr)
  elif len(rr)==2:s=xor2(C,*rr);carry=and2(C,*rr)
  elif len(rr)==1:s=rr[0];carry=None
  else:s=-C.true;carry=None
  out.append(s)
 if carry is not None:out.append(carry)
 return out
def orz(L):
 z=C.var();C.add(-z,*L)
 for v in L:C.add(-v,z)
 return z
# Exact hierarchical occupancy; all size>=100 codes have t<=8 by verified
# Astra nine-cell exclusion + hereditary property.
for k in (4,3,2,1):
 terms=[]
 for T in combinations(range(7),k):
  if k==4:
   d=defaultdict(list)
   for w,x in X.items():d[tuple(w[i] for i in T)].append(x)
   for y,q in d.items():
    u=[C.count(q,t) for t in range(1,4)];C.atmost(q,3)
    occ[T,y]=u;terms.extend((v,j) for j,v in enumerate(u) if j)
  else:
   j=next(i for i in range(7) if i not in T);S=tuple(sorted(T+(j,)));idx=S.index(j)
   cap={3:9,2:18 if N==105 else 19,1:39}[k]
   for y in product(range(3),repeat=k):
    q=[occ[S,y[:idx]+(a,)+y[idx:]] for a in range(3)]
    u=C.merge_unary(C.merge_unary(q[0],q[1],cap),q[2],cap);occ[T,y]=u
    if k in (3,2):C.add(-u[-1])
    if k==1:
     if N==105:C.add(u[34]);C.add(-u[35])
     else:C.add(u[25]);C.add(-u[38])
    terms.extend((v,j) for j,v in enumerate(u) if j)
 B[k]=wsum(terms)
 print('moments',k,C.n,len(C.C),flush=True)
# Total size N, all coordinate marginals already exact. Enforce once.
C.exact_groups([occ[(0,),(a,)] for a in range(3)],N)
# Published mixed bounds54 and74; no reliance on Lyons.
# For N105 balanced pair tables imply each cell<=17 via complementary pair.
if N==100:
 for T in combinations(range(7),2):
  for a,b in product(range(3),repeat=2):
   q=[occ[T,(i,j)] for i,j in product(range(3),repeat=2) if i!=a and j!=b]
   p=C.merge_unary(C.merge_unary(q[0],q[1],55),C.merge_unary(q[2],q[3],55),55)
   C.add(-p[54])
# All-except-one Astra crossing (coordinate6 nominated WLOG).
# At n35, q=2 impossible: no-low 2five+one low complete zero;
# single size6 row/column need >=4 deficits but total3; two size5
# on distinct tables cannot have low2 (one deficit site cannot cover row+col);
# same table at most one2 or a1 (latter cannot cover both marked rows/cols).
# Thus q>=3 for nonexceptional 35-word sections.
exception=[C.var() for _ in range(7)]
C.add(*exception);C.atmost(exception,1)
for i in range(7):
 for a in range(3):
  n=occ[(i,),(a,)];U=[occ[T,y] for T in combinations(range(7),3) if i in T for y in product(range(3),repeat=3) if y[T.index(i)]==a]
  marks=[v for u in U for v in u[4:]]
  if N==105:C.add(C.count(marks,3))
  else:
   for k in range(1,6):C.add(exception[i],-n[32+k],C.count(marks,k))
   C.add(exception[i],-n[34],C.count(marks,3))
# General section compatibility and marked-owner theorem, for N100.
if N==100:
 def conj(L):
  z=C.var()
  for x in L:C.add(-z,x)
  C.add(z,*[-x for x in L]);return z
 clean={};clean12={};dirty={};axis=[];axis12=[];daxis=[]
 for i in range(7):
  for a in range(3):
   cells=[(T,y,occ[T,y]) for T in combinations(range(7),3) if i in T for y in product(range(3),repeat=3) if y[T.index(i)]==a]
   U=[u for T,y,u in cells];n=occ[(i,),(a,)]
   ok=conj([u[2] for u in U]+[-u[5] for u in U]);okd=conj([u[1] for u in U]+[-u[5] for u in U])
   H=[u[4] for u in U];L=[-u[2] for u in U]
   h1,h2,h3,h4=[C.count(H,j) for j in (1,2,3,4)]
   l1,l2,l3=[C.count(L,j) for j in (1,2,3)]
   clean[i,a]=conj([n[33],-n[34],ok,h1,-h2])
   clean12[i,a]=conj([n[33],-n[34],ok,h1,-h3])
   dirty[i,a]=conj([n[33],-n[34],okd,h1,-h2,l1,-l2])
   C.add(-n[34],n[35],-ok,-h2,h3)
   C.add(-n[33],n[34],-okd,-h1,h2,-l2,l3)
   C.add(-n[34],n[35],-okd,-h2,h3,-l1,l2)
   for j in range(7):
    if j==i:continue
    sharing=C.count([u[4] for T,y,u in cells if j in T],2)
    C.add(-n[34],-ok,-h3,h4,-sharing)
  axis.append(orz([clean[i,a] for a in range(3)]));axis12.append(orz([clean12[i,a] for a in range(3)]));daxis.append(orz([dirty[i,a] for a in range(3)]))
 C.atmost(axis,3);C.atmost(daxis,1)
 for T in combinations(range(7),3):
  for i in T:
   j,k=[h for h in T if h!=i];C.add(-daxis[i],-axis[j],-axis[k])
   for a in range(3):C.add(-clean[i,a],-axis[j],-axis[k],*[occ[T,y][4] for y in product(range(3),repeat=3) if y[T.index(i)]==a])
 # Six known clean q1/q2 axes require >=10 DISTINCT literal size-five cells.
 Z=[conj([occ[T,y][4],-occ[T,y][5]]) for T in combinations(range(7),3) for y in product(range(3),repeat=3)]
 C.add(-C.count(axis12,6),C.count(Z,10))
 print('global clean/dirty owner clauses',C.n,len(C.C),flush=True)
# Delsarte linear positivity in exact B moments.
# E3=B4,E4=B3-4B4,E5=B2-3B3+6B4,E6=B1-2B2+3B3-4B4,E7=choose(N,2)-B1+B2-B3+B4.
P=comb(N,2)
def ck(n,k):return comb(n,k) if 0<=k<=n else 0
def K(k,d):return sum((-1)**j*2**(k-j)*ck(d,j)*ck(7-d,k-j) for j in range(k+1))
coefrows=[(0,0,0,0,1),(0,0,0,1,-4),(0,0,1,-3,6),(0,1,-2,3,-4),(P,-1,1,-1,1)]
def linear_ge(coef,rhs=0):
 c0=coef[0];terms=[]
 for k in range(1,5):
  w=coef[k]
  if w<0:c0+=w*((1<<len(B[k]))-1)
  for j,v in enumerate(B[k]):
   if w:terms.append((v if w>0 else -v,abs(w)<<j))
 bits=wsum(terms)
 if rhs-c0>0:ge(C,bits,rhs-c0)
for r in coefrows:linear_ge(r)
for k in range(1,8):
 coeff=[sum(2*K(k,d)*coefrows[d-3][i] for d in range(3,8)) for i in range(5)]
 coeff[0]+=N*K(k,0);linear_ge(coeff)
if N==100:ge(C,B[3],4836)
# Shared, bounded binary representations of each occupancy's cost and
# factorial moments. This is the same exact rule set as pub_cost_sat.
U3=[(T,y,occ[T,y]) for T in combinations(range(7),3) for y in product(range(3),repeat=3)]
def signed_le(terms,const=0,rhs=0):
 q=[]
 for x,w in terms:
  if x==-C.true:continue
  if x==C.true:const+=w;continue
  if w>0:q.append((x,w))
  elif w<0:const+=w;q.append((-x,-w))
 bits=wsum(q)
 if rhs-const<0:C.add()
 else:le(C,bits,rhs-const)
def cost(t):return (t-3)*(t-4)//2
def limitbits(bits,maxval):
 n=maxval.bit_length()
 for x in bits[n:]:C.add(-x)
 bits=bits[:n];le(C,bits,maxval);return bits
def bitvals(bits,coef=1):return [(x,coef<<j) for j,x in enumerate(bits) if x!=-C.true and coef]
def cellbits(z,values):
 out=[]
 for j in range(max(values).bit_length()):
  q=[x for x,v in zip(z,values) if (v>>j)&1]
  out.append(-C.true if not q else q[0] if len(q)==1 else orz(q))
 return out
byT=defaultdict(list);F2=[];J3=[];J4=[]
for T,y,u in U3:
 z=[-u[0]]+[and2(C,u[t-1],-u[t]) for t in range(1,8)]+[u[7]]
 byT[T].extend(bitvals(cellbits(z,[cost(t) for t in range(9)])))
 F2.extend(bitvals(cellbits(z,[cost(t)**2 for t in range(9)])))
 J3.extend(bitvals(cellbits(z,[comb(t,3) if t>=3 else 0 for t in range(9)])))
 J4.extend(bitvals(cellbits(z,[comb(t,4) if t>=4 else 0 for t in range(9)])))
RT={T:limitbits(wsum(q),204) for T,q in byT.items()}
Rb=limitbits(wsum([z for u in RT.values() for z in bitvals(u)]),7140)
RI=[limitbits(wsum([z for T,u in RT.items() if i in T for z in bitvals(u)]),3060) for i in range(7)]
F2=limitbits(wsum(F2),71400);J3=limitbits(wsum(J3),23660);J4=limitbits(wsum(J4),29435)
for den,a,b,num,bt in [(47,1,-1,48,106825),(1,2,-1,3,5215),(1,3,-1,6,8155),(1,-15,7,-5,-39547)]:
 signed_le(bitvals(J3,den*a)+bitvals(J4,den*b)+bitvals(Rb,-num),rhs=bt)
signed_le(bitvals(F2)+bitvals(Rb,-19),rhs=-96)
signed_le(bitvals(F2)+bitvals(Rb,-10))
signed_le(bitvals(Rb)+bitvals(F2,-1))
def square(bits,maxval):
 q=[(x,1<<(2*j)) for j,x in enumerate(bits) if x!=-C.true]
 q.extend((and2(C,x,y),1<<(j+k+1)) for j,x in enumerate(bits) for k,y in enumerate(bits) if j<k and x!=-C.true and y!=-C.true)
 return limitbits(wsum(q),maxval)
R2=square(Rb,7140**2)
P2=limitbits(wsum([z for u in RT.values() for z in bitvals(square(u,204**2))]),35*204**2)
A2=limitbits(wsum([z for u in RI for z in bitvals(square(u,3060**2))]),7*3060**2)
signed_le(bitvals(A2)+bitvals(R2,-3)+bitvals(Rb,6),rhs=12)
signed_le(bitvals(P2)+bitvals(R2,-1)+bitvals(Rb,2),rhs=2)
signed_le(bitvals(P2,3)+bitvals(A2,-1))
signed_le(bitvals(A2)+bitvals(P2,-1)+bitvals(R2,-2))
print('global shared cost squares + histogram constraints',C.n,len(C.C),flush=True)
# Novel global switching constraints, unconditional published mixed pair cap74.
# Pair slice size74 saturates the published mixed cap, hence maximal.
tails=list(product(range(3),repeat=6))
def lift(t,i,a):return t[:i]+(a,)+t[i:]
def near(t,dist):
 for J in combinations(range(len(t)),dist):
  for vs in product(*[[x for x in range(3) if x!=t[j]] for j in J]):
   z=list(t)
   for j,a in zip(J,vs):z[j]=a
   yield tuple(z)
for i in range(7):
 for a,b in [(a,b) for a in range(3) for b in range(3) if a!=b]:
  c=3-a-b;n=occ[(i,),(c,)];guard=[n[26]]
  for t in tails:
   q1=[t]+list(near(t,1));q2=q1+list(near(t,2))
   C.add(*guard,*[X[lift(z,i,a)] for z in q2],*[X[lift(z,i,b)] for z in q1])
 print('maximal pair axis',i,C.n,len(C.C),flush=True)
# Global signed-port Kempe imbalance bounds.
for i in range(7):
 for a,b in combinations(range(3),2):
  c=3-a-b;n=occ[(i,),(c,)];miss=[]
  for x in W:
   if x[i] not in (a,b):continue
   target=b if x[i]==a else a;t=x[:i]+x[i+1:]
   q=[X[lift(z,i,target)] for z in near(t,2)]
   if N==105:C.add(-X[x],*q)
   else:
    z=C.var();miss.append(z);C.add(z,-X[x],*q)
  if N==100:
   bits=wsum([(x,1) for x in miss+n]);le(C,bits,148-N)
 print('switching axis',i,C.n,len(C.C),flush=True)
# 105 equilibrium: every outside word has at least two selected blockers,
# else insert or swap and break pair-cap70 balanced marginals.
if N==105:
 for x in W:
  q=[X[z] for z in near(x,1)]+[X[z] for z in near(x,2)]
  C.add(X[x],C.count(q,2))
# 105 all marginals balanced => all first Fourier coefficients vanish
# already imposed by exact symbol counts.
json.dump(dict(nv=C.n,nc=len(C.C),occ=[[T,y,u] for (T,y),u in occ.items()],B=B,RT=[[T,u] for T,u in RT.items()],Rb=Rb,R2=R2,P2=P2,A2=A2,J3=J3,J4=J4,F2=F2,exception=exception),open(out+'.map','w'))
C.dump(out);print('model final',N,C.n,len(C.C),flush=True)
open(out+'.meta','w').write(json.dumps({'N':N,'nv':C.n,'nc':len(C.C),'scope':'unconditional published mixed cap74/54 plus independently replayed Astra and exact global R/cost/aggregate hull inequalities'}))
