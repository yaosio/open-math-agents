"""Global exact six-neighbor shell and full-six component path inequalities.
Relies on independently replayed shell caps t=5<=27,t=6<=23 unconditionally
(and t7<=12,t8<=6 from perfect completion); maximal type atlas exact.
Encode sum of three existing pair-cell counters, which equals shell+3t.
No new expensive cardinality circuit. Global path clauses use closed
three-tail-set six-neighbor geometry, see verify_full6_component_atlas.
"""
import sys,json,itertools as I,collections as Cc
from cnf_counter import CNF
m=json.load(open(sys.argv[1]));a=json.load(open(sys.argv[2]));d=json.load(open(sys.argv[3]));C=CNF(d['nv']);occ={(tuple(T),tuple(y)):u for T,y,u in m['occ']}
P=list(I.product(range(3),repeat=3));D=[[sum(a!=b for a,b in zip(p,q)) for q in P] for p in P];N=[[j for j in range(27) if D[i][j]==1] for i in range(27)]
# all minimum violating positive threshold triples for sum>bound
def over(bound,cap=18):
 return [(i,j,bound+1-i-j) for i in range(1,cap+1) for j in range(1,cap+1) if 1<=bound+1-i-j<=cap]
def pair_counters(T,y):
 return [occ[(T[:j]+T[j+1:],y[:j]+y[j+1:])] for j in range(3)]
for T in I.combinations(range(7),3):
 for y in P:
  u=occ[T,y];V=pair_counters(T,y)
  for t,b in [(5,42),(6,41)]:
   for p in over(b):C.add(-u[t-1],*[-v[k-1] for v,k in zip(V,p)])
print('global shell sum clauses',len(C.C)-1,flush=True)
# Exact component path patterns; three consecutive steps cycle three
# distinct colors (neighbor-neighbor prefix distance<=2). Endpoints of
# any simple length3k path have equal tail six-set, so need prefix d=3.
bad=set()
def paths(A):
 if len(A)-1 in (3,6,9) and D[A[0]][A[-1]]<3:
  bad.add(tuple(sorted(A)));return
 if len(A)>=10:return
 for j in N[A[-1]]:
  if j in A:continue
  if any(D[j][i]==1 for i in A[1:-1]):continue
  if len(A)>2 and D[j][A[-3]]<3:
   bad.add(tuple(sorted(A[-3:]+[j])));continue
  paths(A+[j])
for i in range(27):paths([i])
S=[]
for q in sorted(bad,key=lambda x:(len(x),x)):
 if not any(set(x)<=set(q) for x in S):S.append(q)
assert Cc.Counter(map(len,S))=={4:729,7:1944}
before=len(C.C)
for T in I.combinations(range(7),3):
 U=[occ[T,y][5] for y in P]
 for i in range(27):
  for q in I.combinations(N[i],3):C.add(-U[i],*[-U[j] for j in q])
 for q in S:C.add(*[-U[j] for j in q])
print('global degree/path clauses',len(C.C)-before,flush=True)
# Sharper anchor-specific caps for the eleven exact types in metadata.
caps=[24,18,12,6,18,23,24,25,27,27,23]
individual=[4,3,2,1,3,4,4,5,5,5,6]
for i,(sel,H,T,_,words) in enumerate(a['reps']):
 T=tuple(T);assert T==(0,1,2)
 V=pair_counters(T,(0,0,0))
 for p in over(caps[i]+3*H):C.add(-sel,*[-v[k-1] for v,k in zip(V,p)])
 for j in N[0]:C.add(-sel,-occ[T,P[j]][individual[i]])
C.dump(sys.argv[4]);json.dump(dict(nv=C.n,nc=len(C.C)),open(sys.argv[4]+'.meta','w'))
print('exact shell+component delta',C.n-d['nv'],len(C.C),flush=True)
