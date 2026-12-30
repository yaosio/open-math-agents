"""Compact exact word feasibility model. Cover all 35 triple projections
with just 12 four-projections; omit expensive redundant Delsarte/owner/
switching circuits while retaining strong exact shell/support/cost cuts
as follow-on deltas. All 2187 words, pair distances, exact size100 remain.
"""
import sys,json,itertools as I
from collections import defaultdict
from cnf_counter import CNF
from binary_count import full,xor2,and2,ge,le
sys.setrecursionlimit(10000)
N=100;out=sys.argv[1];W=list(I.product(range(3),repeat=7));X={w:i+1 for i,w in enumerate(W)};C=CNF(len(W));occ={}
C.add(X[(0,)*7]);C.add(X[(0,0,0,1,1,1,0)])
for w,x in X.items():
 for i in range(7):
  for a in range(w[i]+1,3):C.add(-x,-X[w[:i]+(a,)+w[i+1:]])
 for i,j in I.combinations(range(7),2):
  for a in range(w[i]+1,3):
   for b in range(3):
    if b==w[j]:continue
    z=list(w);z[i]=a;z[j]=b;C.add(-x,-X[tuple(z)])
cover=[(0,1,2,3),(0,1,2,4),(0,1,2,6),(0,1,5,6),(0,2,3,5),(0,3,4,6),(0,4,5,6),(1,2,4,5),(1,3,4,5),(1,3,4,6),(2,3,4,6),(2,3,5,6)]
TT=list(I.combinations(range(7),3));assert len(set(cover))==12 and all(any(set(t)<=set(s) for s in cover) for t in TT)
# Every five-coordinate projection is injective. Use occupied 5-cells
# as shared bits, then count only three bits for each 4-cell.
five=list(I.combinations(range(7),5))
for n5 in range(1,22):
 cover5=next((A for A in I.combinations(five,n5) if all(any(set(T)<=set(S) for S in A) for T in cover)),None)
 if cover5 is not None:break
assert cover5 and all(any(set(T)<=set(S) for S in cover5) for T in cover)
print('five-projection cover',cover5,flush=True)
for S in cover5:
 d=defaultdict(list)
 for w,x in X.items():d[tuple(w[i] for i in S)].append(x)
 for y,q in d.items():
  z=C.var();C.add(-z,*q)
  for x in q:C.add(-x,z)
  occ[S,y]=[z]
for T in cover:
 S=next(S for S in cover5 if set(T)<=set(S));j=next(i for i in S if i not in T);idx=S.index(j)
 for y in I.product(range(3),repeat=4):
  q=[occ[S,y[:idx]+(a,)+y[idx:]][0] for a in range(3)]
  occ[T,y]=[C.count(q,t) for t in range(1,4)]
print('covered 4-projection counters',C.n,len(C.C),flush=True)
for k in (3,2,1):
 Sset=cover if k==3 else list(I.combinations(range(7),k+1));lim={3:9,2:19,1:39}[k]
 for T in I.combinations(range(7),k):
  S=next(s for s in Sset if set(T)<=set(s));j=next(i for i in S if i not in T);idx=S.index(j)
  for y in I.product(range(3),repeat=k):
   q=[occ[S,y[:idx]+(a,)+y[idx:]] for a in range(3)]
   u=C.merge_unary(C.merge_unary(q[0],q[1],lim),q[2],lim);occ[T,y]=u
   C.add(-u[-1])
   if k==1:C.add(u[25])
 print('occupancy',k,C.n,len(C.C),flush=True)
C.exact_groups([occ[(0,),(a,)] for a in range(3)],100)
for T in I.combinations(range(7),2):
 for a,b in I.product(range(3),repeat=2):
  # Complement-of-row-and-column count equals 100 - n_i - n_j + n_ij.
  # Thus <=54 iff n_ij <= n_i+n_j-46. Enumerate all upper bounds
  # p,q for the two one-coordinate counts, using monotone thresholds.
  u=occ[(T[0],),(a,)];v=occ[(T[1],),(b,)];w=occ[T,(a,b)]
  for p in range(26,39):
   for q in range(26,39):
    k=p+q-46
    if k>=18:continue
    assert k>=0
    C.add(u[p],v[q],-w[k])
exception=[C.var() for i in range(7)];C.add(*exception);C.atmost(exception,1)
for i in range(7):
 for a in range(3):
  n=occ[(i,),(a,)];U=[occ[T,y] for T in TT if i in T for y in I.product(range(3),repeat=3) if y[T.index(i)]==a]
  marks=[v for u in U for v in u[4:]]
  for k in range(1,6):C.add(exception[i],-n[32+k],C.count(marks,k))
  C.add(exception[i],-n[34],C.count(marks,3))
print('Astra crossing + mixed',C.n,len(C.C),flush=True)
def OR(L):
 if not L:return -C.true
 if len(L)==1:return L[0]
 z=C.var();C.add(-z,*L)
 for x in L:C.add(-x,z)
 return z
def sumweights(terms):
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
  r=list(row)+([carry] if carry is not None else [])
  if len(r)==3:s,carry=full(C,*r)
  elif len(r)==2:s=xor2(C,*r);carry=and2(C,*r)
  elif len(r)==1:s=r[0];carry=None
  else:s=-C.true;carry=None
  out.append(s)
 if carry is not None:out.append(carry)
 return out
def bitvals(u):return [(x,1<<i) for i,x in enumerate(u) if x!=-C.true]
P=list(I.product(range(3),repeat=3));NB=[[j for j,q in enumerate(P) if sum(a!=b for a,b in zip(p,q))==1] for p in P]
RT={};highcounts=[]
for T in TT:
 terms=[]
 for y in P:
  u=occ[T,y];z=[-u[0]]+[and2(C,u[t-1],-u[t]) for t in range(1,8)]+[u[7]];v=[(t-3)*(t-4)//2 for t in range(9)]
  terms.extend((OR([x for x,val in zip(z,v) if val>>j&1]),1<<j) for j in range(4))
 r=sumweights(terms);le(C,r,113);RT[T]=r[:7]
 U=[occ[T,y][5] for y in P];C.atmost(U,10);n10=C.count(U,10);highcounts.append((T,n10))
 iso=[]
 for i,u in enumerate(U):
  z=C.var();iso.append(z);C.add(-z,u)
  for j in NB[i]:C.add(-z,-U[j])
  C.add(z,-u,*[U[j] for j in NB[i]])
 C.add(-n10,C.count(iso,3))
Rb=sumweights([z for u in RT.values() for z in bitvals(u)]);ge(C,Rb,6);le(C,Rb,35*113)
print('exact cost and high-count',C.n,len(C.C),flush=True)
C.dump(out);json.dump(dict(nv=C.n,nc=len(C.C),occ=[[T,y,u] for (T,y),u in occ.items()],RT=[[T,u] for T,u in RT.items()],Rb=Rb,exception=exception,highcounts=highcounts,cover=cover,cover5=cover5),open(out+'.map','w'));json.dump(dict(nv=C.n,nc=len(C.C)),open(out+'.meta','w'))
print('final compact base',C.n,len(C.C),flush=True)
