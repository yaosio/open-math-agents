"""Exact compatibility of the unique 12-full-six support geometry.
Fix its six-cycle's closed tail triple up to full isometry, enumerate
ordered adjacent-pair tail placements for remaining three components.
No lower-occupancy cells required in this relaxation.
"""
import itertools as I,json,sys
P=list(I.product(range(3),repeat=3));Q=list(I.product(range(3),repeat=4));idx={q:i for i,q in enumerate(Q)}
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
A=json.load(open(sys.argv[1]))['reps'];W=next(w for sel,H,T,a,w in A if H==6 and tuple(w[0][3:])==(0,0,0,0) and False) if False else A[10][-1]
A0=tuple(sorted(tuple(w[3:]) for w in W))
def neigh(S):
 V=[z for z in Q if all(D(z,w)>=2 for w in S)];out=[]
 def rec(A,V):
  if len(A)==6:out.append(tuple(sorted(A)));return
  for i,z in enumerate(V):
   if len(A)+len(V)-i<6:break
   rec(A+[z],[w for w in V[i+1:] if D(z,w)>=3])
 rec([],V);return out
S=[A0]+neigh(A0);assert len(S)==3
def mask(A):return sum(1<<idx[x] for x in A)
S0=list(map(mask,S));allpairs=set()
for p in I.permutations(range(4)):
 for s in I.product((1,2),repeat=4):
  for t in Q:
   V=[mask(tuple(tuple((s[j]*w[p[j]]+t[j])%3 for j in range(4)) for w in U)) for U in S]
   allpairs.update((V[i],V[j]) for i in range(3) for j in range(3) if i!=j)
print('all oriented neighboring six-set placements',len(allpairs),'six-sets',len({p[0] for p in allpairs}),flush=True)
m=20538273;cycle=[5,8,7,16,13,14];edges=[(0,9),(19,20),(21,24)]
assert set(cycle+list(sum(edges,())))=={i for i in range(27) if m>>i&1}
assert all(D(P[x],P[y])==1 for x,y in zip(cycle,cycle[1:]+cycle[:1]))
for s in [(S0[0],S0[1],S0[2]),(S0[0],S0[2],S0[1])]:
 Amap=dict(zip(cycle,s+s));domains=[]
 for p,q in edges:
  b=[]
  for x in (p,q):
   z=0
   for y,T in Amap.items():
    if D(P[x],P[y])<3:z|=T
   b.append(z)
  L=[(x,y) for x,y in allpairs if not (x&b[0] or y&b[1])]
  domains.append(L)
 print('orientation domains',list(map(len,domains)),flush=True)
 def compatible(i,x,j,y):
  return all(not(x[a]&y[b]) for a in range(2) for b in range(2) if D(P[edges[i][a]],P[edges[j][b]])<3)
 # count pair domains then exact triples, with short-circuit if impossible.
 M=[]
 for i,j in ((0,1),(0,2),(1,2)):
  cnt=sum(compatible(i,x,j,y) for x in domains[i] for y in domains[j]);M.append(cnt)
 print('cross pair counts',M,flush=True)
 count=0;wit=None
 for x in domains[0]:
  for y in domains[1]:
   if not compatible(0,x,1,y):continue
   for z in domains[2]:
    if compatible(0,x,2,z) and compatible(1,y,2,z):
     count+=1
     if wit is None:wit=(x,y,z)
 print('full gluing count',count,'witness',wit,flush=True)
