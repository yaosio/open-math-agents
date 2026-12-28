# Independent flip-graph enumeration + nauty graph equivalence.
# Checks explicit 5-way no-three-types certificate and hard n=9 pairs.
import json,itertools,collections,time
from pathlib import Path
import pynauty
p=Path(__file__).resolve().parent.parent
if (p/'data').exists():p=p/'data'
W=json.load(open(p/'witness9.json'))
def orient(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def hull(P):
 L=sorted(range(len(P)),key=lambda i:P[i])
 def chain(L):
  s=[]
  for i in L:
   while len(s)>1 and orient(P[s[-2]],P[s[-1]],P[i])<=0:s.pop()
   s.append(i)
  return s[:-1]
 return set(chain(L)+chain(L[::-1]))
def crossing(P,e,f):
 a,b=e;c,d=f
 return len(set(e+f))==4 and orient(P[a],P[b],P[c])*orient(P[a],P[b],P[d])<0 and orient(P[c],P[d],P[a])*orient(P[c],P[d],P[b])<0
def alltypes(P):
 n=len(P);H=hull(P);assert len(H)==3
 assert all(orient(*tr) for tr in itertools.combinations(P,3))
 E=list(itertools.combinations(range(n),2));K=[0]*len(E)
 for i,j in itertools.combinations(range(len(E)),2):
  if crossing(P,E[i],E[j]):K[i]|=1<<j;K[j]|=1<<i
 x=0
 for i,k in enumerate(K):
  if not x&k:x|=1<<i
 assert x.bit_count()==3*n-6
 Q=[x];seen={x};types=set()
 for x in Q:
  adj={i:[] for i in range(n)}
  for i,(u,v) in enumerate(E):
   if x>>i&1:adj[u].append(v);adj[v].append(u)
   else:
    y=K[i]&x
    if y.bit_count()==1:
     z=(x^y)|(1<<i)
     if z not in seen:seen.add(z);Q.append(z)
  G=pynauty.Graph(n,adjacency_dict=adj,vertex_coloring=[H,set(range(n))-H])
  types.add(pynauty.certificate(G))
 return len(Q),types
S={};t=time.perf_counter()
for i,P in W.items():
 count,C=alltypes(P);S[i]=C
 print(i,'triangulations',count,'types',len(C),flush=True)
I=['0','17549','35661','55195','55230']
occ=collections.Counter(x for i in I for x in S[i])
assert max(occ.values())==2
for i,j in itertools.combinations(I,2):assert S[i]&S[j]
for j in ['52275','55192','55198']:assert len(S['0']&S[j])==1
print('Verified max multiplicity',max(occ.values()),'and the three unique type pairs; seconds',time.perf_counter()-t)
