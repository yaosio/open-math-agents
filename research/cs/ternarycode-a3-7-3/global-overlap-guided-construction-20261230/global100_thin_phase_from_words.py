"""Phase preferences from arbitrary given 100 near-set word ID files.
Requires an actual normalized five-word anchor among words; preserves
that as selector phase. No assumptions on underlying actual distance.
"""
import sys,itertools as I,json,collections
W=list(I.product(range(3),repeat=7))
M=json.load(open(sys.argv[1]));X=json.load(open(sys.argv[2]))['X'];A=json.load(open(sys.argv[3]));R=list(map(set,A['reps']))
with open(sys.argv[4],'w') as f:
 for p in sys.argv[5:]:
  Q=set(map(int,open(p).read().split()));assert len(Q)==100 and any(r<=Q for r in R)
  C={}
  for k in (4,5):
   for T in I.combinations(range(7),k):C[T]=collections.Counter(tuple(W[i][j] for j in T) for i in Q)
  h=[]
  for T,q,u in M['occ']:
   v=C[tuple(T)][tuple(q)];h.extend(z if v>=i+1 else -z for i,z in enumerate(u))
  for T,q,u in M['binary']:
   v=C[tuple(T)][tuple(q)];h.extend(z if v>>i&1 else -z for i,z in enumerate(u))
  h.extend(x if i in Q else -x for i,x in enumerate(X))
  j=next(k for k,r in enumerate(R) if r<=Q);h.extend(x if k==j else -x for k,x in enumerate(A['selectors']))
  D={}
  for v in h:D.setdefault(abs(v),v)
  h=list(D.values());print(len(h),*h,file=f)
