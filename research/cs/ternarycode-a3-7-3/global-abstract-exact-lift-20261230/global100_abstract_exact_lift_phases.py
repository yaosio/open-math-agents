"""Pure phases deriving from actual near100 projected seeds. Swap visible
coordinates0 and4 to move the chosen D3 pair to last3; counts and exact
word-selection bits are preferred assignments only, never constraints.
"""
import sys,itertools as I,json,collections
W=list(I.product(range(3),repeat=7));P=list(I.product(range(3),repeat=5));ix={w:i for i,w in enumerate(W)}
A=json.load(open(sys.argv[1]));M=json.load(open(sys.argv[2]));X=json.load(open(sys.argv[3]))['X'];O=M['occ'];B=M['binary']
with open(sys.argv[5],'w') as out:
 for line in open(sys.argv[4]):
  n,*L=map(int,line.split());assert n==len(L);V=set(v for v in L if v>0);q=[]
  for i,x in enumerate(A['X']):
   if x not in V:continue
   a,b=[next(j for j,t in enumerate(row) if t in V) for row in A['Y'][i]];w=list(P[i]+(a,b));w[0],w[4]=w[4],w[0];q.append(tuple(w))
  Q=set(q);assert len(Q)==100 and (0,)*7 in Q and (0,0,0,0,1,1,1) in Q
  C={}
  for k in range(1,6):
   for T in I.combinations(range(7),k):C[T]=collections.Counter(tuple(w[j] for j in T) for w in Q)
  h=[]
  for T,p,u in O:
   v=C[tuple(T)][tuple(p)];h.extend(z if v>=i+1 else -z for i,z in enumerate(u))
  for T,p,u in B:
   v=C[tuple(T)][tuple(p)];h.extend(z if v>>i&1 else -z for i,z in enumerate(u))
  h.extend(x if w in Q else -x for w,x in zip(W,X))
  D={}
  for v in h:D.setdefault(abs(v),v)
  h=list(D.values());assert len(set(map(abs,h)))==len(h)
  print(len(h),*h,file=out)
