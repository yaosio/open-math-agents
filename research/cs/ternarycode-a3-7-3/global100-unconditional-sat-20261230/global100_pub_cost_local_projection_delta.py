"""Exact strengthening delta for global100_pub_cost_sat_optimized.py.
Published mixed shortening bounds, perfect-completion sibling caps, Astra
nonempty36, and global abstract projection hull. No conditional Lyons.
"""
import sys,json
from itertools import product,combinations
from math import comb,gcd
from fractions import Fraction
from cnf_counter import CNF
from binary_count import full,xor2,and2,ge,le
import numpy as np
from scipy.spatial import ConvexHull
p=sys.argv[1];out=sys.argv[2];d=json.load(open(p));N=100
assert d['nv']==713073 and d['nc']==3876943
occ={(tuple(T),tuple(y)):u for T,y,u in d['occ']};RT={tuple(T):u for T,u in d['RT']}
C=CNF(d['nv'])
def at(u,k):return C.true if k<=0 else (-C.true if k>len(u) else u[k-1])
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
def bitvals(u,coef=1):return [(x,coef<<j) for j,x in enumerate(u) if x!=-C.true and coef]
def limit(u,b):
 n=b.bit_length()
 for x in u[n:]:C.add(-x)
 u=u[:n];le(C,u,b);return u
# One-axis complement in a parent gives a mixed 1 binary code.
for k,cap in ((2,33),(3,12),(4,6)):
 for T in combinations(range(7),k):
  for y in product(range(3),repeat=k):
   u=occ[T,y]
   for j in range(k):
    parent=occ[T[:j]+T[j+1:],y[:j]+y[j+1:]]
    for t in range(1,min(len(u),len(parent)-cap)+1):C.add(-parent[cap+t-1],u[t-1])
# Two-axis complement bound 54, direct propagation.
for T in combinations(range(7),2):
 for y in product(range(3),repeat=2):
  u=occ[T,y];r=occ[(T[0],),(y[0],)];s=occ[(T[1],),(y[1],)]
  for t in range(1,len(u)+1):
   for a in range(26,39):
    b=46+t-a
    if b<=26:continue
    C.add(at(r,a+1),-at(u,t),at(s,b))
# Perfect completion size7/8 in length4. The holes in omitted perfect
# radius-one balls admit at most one word each in a sibling slice.
# Prior exact rooted catalogue and published classifications, verified.
W=list(product(range(3),repeat=7));X={w:i+1 for i,w in enumerate(W)}
for T in combinations(range(7),3):
 for y in product(range(3),repeat=3):
  u=occ[T,y]
  for j in range(3):
   par=occ[T[:j]+T[j+1:],y[:j]+y[j+1:]]
   for t in (7,8):C.add(-u[t-1],-at(par,19-t))
   for a in range(3):
    if a==y[j]:continue
    sib=occ[T,y[:j]+(a,)+y[j+1:]]
    for t in (7,8):C.add(-u[t-1],-at(sib,10-t))
   # Astra nonempty36.
   n=occ[(T[j],),(y[j],)];C.add(-at(n,36),u[0])
print('published local delta',C.n-d['nv'],len(C.C),flush=True)
# Exact projection-pair intersection counts via factor-shared products:
# P_s = 2 sum_{T<U, |T&U|=s} R_T R_U, s<3; P_3 already in base.
TT=list(RT);S=set(TT);Ps={}
for z in range(3):
 terms=[]
 for j,T in enumerate(TT):
  Q=[U for U in TT[j+1:] if len(set(T)&set(U))==z]
  if not Q:continue
  # Share the R_T factor across an entire intersection class.
  summed=limit(wsum([x for U in Q for x in bitvals(RT[U])]),204*len(Q))
  for i,x in enumerate(RT[T]):
   for k,y in enumerate(summed):
    if x!=-C.true and y!=-C.true:terms.append((and2(C,x,y),1<<(i+k+1)))
 Ps[z]=limit(wsum(terms),7140**2)
Ps[3]=d['P2'];R2=d['R2']
profiles=np.loadtxt('/tmp/a373-r6-abstract-projection-profiles.txt',dtype=np.int64);pts=profiles[:,:3];hull=ConvexHull(pts);norms=set()
for face in hull.simplices:
 a,b,c=pts[face];g=np.cross(b-a,c-a);gg=max(1,int(np.gcd.reduce(np.abs(g))));g//=gg
 vals=pts@g
 if not np.all(vals<=a@g):g=-g;vals=-vals
 assert np.all(vals<=a@g);H=int(a@g);key=tuple(map(int,g))+(H,)
 if key in norms:continue
 norms.add(key);g=np.r_[g,0];gmax=int(g.max());alpha=Fraction(49*gmax-H,13);assert alpha>=gmax
 beta=Fraction(H)-36*alpha;dd=alpha.denominator;nn=alpha.numerator
 signed_le([v for i in range(4) for v in bitvals(Ps[i],dd*int(g[i]))]+bitvals(R2,-nn),rhs=int(beta*dd))
# Exact identity, redundant but strengthens propagation of arithmetic.
signed_le([v for i in range(4) for v in bitvals(Ps[i])]+bitvals(R2,-1))
signed_le([v for i in range(4) for v in bitvals(Ps[i],-1)]+bitvals(R2))
print('global projection hull delta facets',len(norms),'new vars',C.n-d['nv'],'new clauses',len(C.C),flush=True)
C.dump(out);json.dump(dict(nv=C.n,nc=len(C.C),base_nc=d['nc']),open(out+'.meta','w'))
