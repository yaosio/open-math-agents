"""Distinct exact formulation: 243 five-prefix occupancy bits and two
conditional one-hot trits per vertex. Every SAT model is an actual
100-word length7 d>=3 code. Impose all available proved projected
marginal/sphere/palette/face constraints, independently verified learned
uncolorable projected masks, and sound square orientation propagation.
No assumption on unobserved marginals; original pairwise distance exact.
WLOG adjacent occupied projected pair 00000,10000 with hidden00,11:
a size100 code has a distance3 pair (proved), omit two differing axes.
"""
import sys,json,itertools as I
from math import comb
from collections import defaultdict
from cnf_counter import CNF
from binary_count import full,xor2,and2,le
sys.setrecursionlimit(10000)
F=list(I.product(range(3),repeat=5));ix={w:i for i,w in enumerate(F)};C=CNF(243);X={w:i+1 for i,w in enumerate(F)}
Y={w:[[C.var() for _ in range(3)] for _ in range(2)] for w in F};O={}
for w in F:
 x=X[w]
 for row in Y[w]:
  C.add(-x,*row)
  for a in row:C.add(-a,x)
  for a,b in I.combinations(row,2):C.add(-a,-b)
for u,v in I.combinations(F,2):
 d=sum(a!=b for a,b in zip(u,v))
 if d==1:
  for k in range(2):
   for a in range(3):C.add(-Y[u][k][a],-Y[v][k][a])
 elif d==2:
  for a,b in I.product(range(3),repeat=2):C.add(-Y[u][0][a],-Y[v][0][a],-Y[u][1][b],-Y[v][1][b])
for w,a in [((0,0,0,0,0),0),((1,0,0,0,0),1)]:
 C.add(X[w])
 for k in range(2):C.add(Y[w][k][a])
O={ (tuple(range(5)),w):[X[w]] for w in F}
for k,lim in [(4,4),(3,9),(2,19),(1,39)]:
 for T in I.combinations(range(5),k):
  S=tuple(sorted(T+(next(i for i in range(5) if i not in T),)));idx=next(j for j,i in enumerate(S) if i not in T)
  for y in I.product(range(3),repeat=k):
   q=[O[S,y[:idx]+(a,)+y[idx:]] for a in range(3)]
   z=C.merge_unary(C.merge_unary(q[0],q[1],lim),q[2],lim)
   if k>=3:
    # k4: length3 tail d3<=3 follows directly; merge length3 (no overflow).
    if k==3:C.add(-z[-1]) # cap8
   else:C.add(-z[-1])
   O[T,y]=z
   if k==1:C.add(z[25])
C.exact_groups([O[(0,),(a,)] for a in range(3)],100)
print('base exact sign+occupancy',C.n,len(C.C),flush=True)
def at(u,t):return C.true if t<=0 else (-C.true if t>len(u) else u[t-1])
for T in I.combinations(range(5),2):
 for a,b in I.product(range(3),repeat=2):
  u=O[(T[0],),(a,)];v=O[(T[1],),(b,)];w=O[T,(a,b)]
  for p in range(26,39):
   for q in range(26,39):
    k=p+q-46
    if k<18:C.add(u[p],v[q],-w[k])
for k,cap in [(2,33),(3,12),(4,6)]:
 for T in I.combinations(range(5),k):
  for y in I.product(range(3),repeat=k):
   u=O[T,y]
   for j in range(k):
    parent=O[T[:j]+T[j+1:],y[:j]+y[j+1:]]
    for t in range(1,min(len(u),len(parent)-cap)+1):C.add(-parent[cap+t-1],u[t-1])
# Exact projected radius1 packing from tail palette.
for w in F:
 q=[X[w[:j]+(a,)+w[j+1:]] for j in range(5) for a in range(3) if a!=w[j]]
 C.add(*[-x for x in q]);C.add(-X[w],-C.count(q,5))
def faces(k):
 P=list(I.product(range(3),repeat=k))
 for i,j in I.combinations(range(k),2):
  for fixed in I.product(range(3),repeat=k-2):
   for a,b in I.product(range(3),repeat=2):
    yield [w for w in P if w[i]!=a and w[j]!=b and tuple(w[l] for l in range(k) if l not in (i,j))==fixed]
def OR(L):
 if not L:return -C.true
 if len(L)==1:return L[0]
 z=C.var();C.add(-z,*L)
 for x in L:C.add(-x,z)
 return z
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
  r=list(row)+([carry] if carry is not None else [])
  if len(r)==3:s,carry=full(C,*r)
  elif len(r)==2:s=xor2(C,*r);carry=and2(C,*r)
  elif len(r)==1:s=r[0];carry=None
  else:s=-C.true;carry=None
  out.append(s)
 if carry is not None:out.append(carry)
 return out
P3=list(I.product(range(3),repeat=3));NB3=[[i for i,v in enumerate(P3) if sum(a!=b for a,b in zip(u,v))==1] for u in P3]
f3=list(faces(3));bad3=[q for q in I.product(range(9),repeat=4) if sum(q)==23]
G3={k:[q for q in I.product(range(19),repeat=3) if sum(q)==cap+1] for k,cap in [(5,42),(6,41),(7,33),(8,30)]}
for T in I.combinations(range(5),3):
 U=[O[T,y] for y in P3];H=[u[5] for u in U];C.atmost(H,10);n10=C.count(H,10);iso=[];terms=[]
 for i,y in enumerate(P3):
  u=U[i];z=C.var();iso.append(z);C.add(-z,H[i])
  for j in NB3[i]:C.add(-z,-H[j])
  C.add(z,-H[i],*[H[j] for j in NB3[i]])
  V=[O[T[:j]+T[j+1:],y[:j]+y[j+1:]] for j in range(3)]
  for k,Q in G3.items():
   for p in Q:C.add(-u[k-1],*[-v[t-1] for v,t in zip(V,p) if t])
  for j in NB3[i]:
   for k in (7,8):C.add(-u[k-1],-U[j][9-k])
  for j in range(3):C.add(-O[(T[j],),(y[j],)][35],u[0])
  z0=[-u[0]]+[and2(C,u[t-1],-u[t]) for t in range(1,8)]+[u[7]]
  val=[(t-3)*(t-4)//2 for t in range(9)]
  for j in range(4):terms.append((OR([x for x,v in zip(z0,val) if v>>j&1]),1<<j))
 C.add(-n10,C.count(iso,3));le(C,wsum(terms),113)
 for f in f3:
  U=[O[T,y] for y in f]
  for p in bad3:C.add(*[-u[k-1] for u,k in zip(U,p) if k])
  for j in range(4):C.add(*[-u[3] if i==j else -u[5] for i,u in enumerate(U)])
print('triple projected structural cuts',C.n,len(C.C),flush=True)
P4=list(I.product(range(3),repeat=4));NB4=[[i for i,v in enumerate(P4) if sum(a!=b for a,b in zip(u,v))==1] for u in P4];f4=list(faces(4));bad4=[q for q in I.product(range(1,4),repeat=4) if sum(q)==10]+list(set(I.permutations((3,2,2,2))))
for T in I.combinations(range(5),4):
 U=[O[T,y] for y in P4]
 for i,u in enumerate(U):
  f=[U[j][2] for j in NB4[i]];m=[U[j][1] for j in NB4[i]]
  nf=[C.count(f,k) for k in (1,2,3)];nm=[C.count(m,k) for k in (3,5,7)]
  C.add(-u[1],-nf[2]);C.add(-u[1],-nf[1],-nm[0]);C.add(-u[1],-nf[0],-nm[1]);C.add(-u[1],-nm[2]);C.add(-u[2],-nm[0])
 for f in f4:
  V=[O[T,y] for y in f]
  for p in bad4:C.add(*[-u[k-1] for u,k in zip(V,p)])
# Every present square imposes complementary equality on diagonals.
for i,j in I.combinations(range(5),2):
 for w in F:
  for a,b in I.product(range(3),repeat=2):
   if not(a<w[i] and b<w[j]):continue
   x=list(w);x[i]=a;y=list(w);y[j]=b;z=list(x);z[j]=b
   u,v,s,t=w,tuple(z),tuple(x),tuple(y);g=[-X[r] for r in (u,v,s,t)];h=C.var()
   for e,(r,q) in enumerate(((u,v),(s,t))):
    for c in range(2):
     l=h if (e^c)==0 else -h
     for k in range(3):C.add(*g,-l,-Y[r][c][k],Y[q][c][k]);C.add(*g,-l,-Y[q][c][k],Y[r][c][k]);C.add(*g,l,-Y[r][c][k],-Y[q][c][k])
print('four projected cuts + square orientation',C.n,len(C.C),flush=True)
# Independently verified unconditional projected obstructions; actual
# word model has no restrictions on missing coordinate marginal profiles.
M=set()
for p in sys.argv[2:]:
 J=json.load(open(p))
 if isinstance(J,dict):A=J['small']+J['large']
 elif J and isinstance(J[0],dict):A=[q['mask'] for q in J]
 else:A=J
 for q in A:M.add(tuple(sorted(q)))
for q in sorted(M):C.add(*[-(x+1) for x in q])
print('unconditional mask count',len(M),'final',C.n,len(C.C),flush=True)
C.dump(sys.argv[1]);json.dump(dict(nv=C.n,nc=len(C.C),X=[X[w] for w in F],Y=[Y[w] for w in F]),open(sys.argv[1]+'.map','w'))
