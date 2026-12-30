"""Recover Delsarte/pair arithmetic without all 35 four-projection counters.
B1,B2,R are exact from selected-cover occupancy model. Introduce E3 as an
existential integer statistic, lower constrained by known partial B4 and
all length4 tail Jensen bounds, then all actual pair counts E3..E7 must be
nonnegative and satisfy Delsarte. Any actual code has this witness. It
does NOT force E3 to equal actual distance3 count, but is a valid relaxation
of redundant moment constraints in an exact original word-selection model.
"""
import sys,json,itertools as I
from math import comb
from cnf_counter import CNF
from binary_count import full,xor2,and2,ge,le
m=json.load(open(sys.argv[1]));d=json.load(open(sys.argv[2]));C=CNF(d['nv']);O={(tuple(T),tuple(y)):u for T,y,u in m['occ']}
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
def limit(u,v):
 n=v.bit_length()
 for x in u[n:]:C.add(-x)
 u=u[:n];le(C,u,v);return u
def bitvals(u,coef=1):return [(x,coef<<j) for j,x in enumerate(u) if coef]
def lin_ge(terms,const=0,rhs=0):
 q=[]
 for x,w in terms:
  if w>0:q.append((x,w))
  elif w<0:const+=w;q.append((-x,-w))
 u=wsum(q)
 if rhs-const>0:
  if rhs-const>=(1<<len(u)):C.add()
  else:ge(C,u,rhs-const)
B={}
for k in (1,2):
 B[k]=limit(wsum([(v,j) for (T,y),u in O.items() if len(T)==k for j,v in enumerate(u) if j]),comb(100,2)*comb(4,k))
B[3]=m['Rb'];B[4]=[C.var() for _ in range(13)];le(C,B[4],4950)
partial=limit(wsum([(v,j) for (T,y),u in O.items() if len(T)==4 for j,v in enumerate(u) if j]),4950)
lin_ge(bitvals(B[4])+bitvals(partial,-1))
lin_ge(bitvals(partial)+bitvals(B[4],-1))
# For a tail length4 clique of t words, pairs agreeing in each axis
# >= floor-balanced collisions; pair agreement at most one axis. For
# t7,8 perfect completion establishes all pairs d3.
L=[0,0,0,0,4,8,12,21,28]
lin_ge(bitvals(B[4],4)+[(u[j-1],-(L[j]-L[j-1])) for (T,y),u in O.items() if len(T)==3 for j in range(1,9) if L[j]!=L[j-1]])
P=comb(100,2)
rows=[(0,0,0,0,1),(0,0,0,1,-4),(0,0,1,-3,6),(0,1,-2,3,-4),(P,-1,1,-1,1)]
def Ck(n,k):return comb(n,k) if 0<=k<=n else 0
def K(k,j):return sum((-1)**a*2**(k-a)*Ck(j,a)*Ck(7-j,k-a) for a in range(k+1))
def row(r):
 terms=[z for i in range(1,5) for z in bitvals(B[i],r[i])]
 lin_ge(terms,r[0]+4830*r[3])
for r in rows:row(r)
for k in range(1,8):
 r=[sum(2*K(k,j)*rows[j-3][i] for j in range(3,8)) for i in range(5)]
 r[0]+=100*K(k,0);row(r)
C.dump(sys.argv[3]);json.dump(dict(nv=C.n,nc=len(C.C),freeE3=B[4]),open(sys.argv[3]+'.meta','w'))
print('compact free distance moment delta',C.n-d['nv'],len(C.C),flush=True)
