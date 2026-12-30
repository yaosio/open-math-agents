"""Restore exact E3 without direct 27-word counters. Add only enough
five-projection OR bits to cover all 35 four-projections, then count
three bits for each missing 4-cell. The sum of C(n4,2) equals E3 exactly.
"""
import sys,json,itertools as I
from collections import defaultdict
from cnf_counter import CNF
from binary_count import full,xor2,and2,exact
m=json.load(open(sys.argv[1]));d=json.load(open(sys.argv[2]));C=CNF(d['nv'])
O={(tuple(T),tuple(y)):u for T,y,u in m['occ']}
W=list(I.product(range(3),repeat=7));X={w:i+1 for i,w in enumerate(W)}
S=list(map(tuple,m['cover5']));remain=[T for T in I.combinations(range(7),5) if T not in S];F=list(I.combinations(range(7),4))
for k in range(len(remain)+1):
 a=next((A for A in I.combinations(remain,k) if all(any(set(T)<=set(U) for U in S+list(A)) for T in F)),None)
 if a is not None:break
assert a is not None;S+=list(a)
print('additional five projections',a,flush=True)
for T in a:
 q=defaultdict(list)
 for w,x in X.items():q[tuple(w[i] for i in T)].append(x)
 for y,v in q.items():
  z=C.var();C.add(-z,*v)
  for x in v:C.add(-x,z)
  O[T,y]=[z]
for T in F:
 U=next(U for U in S if set(T)<=set(U));idx=next(j for j,i in enumerate(U) if i not in T)
 for y in I.product(range(3),repeat=4):
  if (T,y) in O:continue
  q=[O[U,y[:idx]+(a,)+y[idx:]][0] for a in range(3)]
  O[T,y]=[C.count(q,k) for k in range(1,4)]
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
# C(n,2)=u2+2*u3 for n in 0..3.
B=wsum([(v,j) for (T,y),u in O.items() if len(T)==4 for j,v in enumerate(u) if j])
E=d['freeE3'];assert len(E)==13
for j in range(max(len(B),len(E))):
 x=B[j] if j<len(B) else -C.true;y=E[j] if j<len(E) else -C.true
 C.add(-x,y);C.add(x,-y)
C.dump(sys.argv[3]);json.dump(dict(nv=C.n,nc=len(C.C),freeE3=E,cover=F,cover5=S,occ=[[T,y,u] for (T,y),u in O.items()],RT=m['RT'],Rb=m['Rb'],exception=m['exception']),open(sys.argv[3]+'.meta','w'))
print('exact all-E3 delta',C.n-d['nv'],len(C.C),flush=True)
