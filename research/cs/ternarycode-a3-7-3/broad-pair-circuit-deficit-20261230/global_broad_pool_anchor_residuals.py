"""Every hypothetical size100 has a triple-coordinate cell containing
a valid five-subset (prior unrestricted high-fiber theorem). For a
literal pool enumerate all such actual anchors, remove all conflicts,
and solve only inclusion-maximal distinct residual pools for >=95.
Inclusion is exact; no guessed anchor or symmetry."""
import sys,json,itertools as I,collections
from pathlib import Path
from global_unrestricted_anticode_conditional_dual import W,K,bits
R=json.load(open(sys.argv[1]));idx=int(sys.argv[2]);S=R[idx]['words'];V=sum(1<<w for w in S);A=set()
for T in I.combinations(range(7),3):
 G=collections.defaultdict(list)
 for w in S:G[tuple(W[w][j] for j in T)].append(w)
 for B in G.values():
  B=sorted(B)
  def dfs(P,z,j):
   if len(P)==5:A.add(tuple(P));return
   if len(B)-j<5-len(P):return
   for k in range(j,len(B)):
    w=B[k]
    if z>>w&1:continue
    dfs(P+[w],z|K[w],k+1)
  dfs([],0,0)
D={};small=0
for P in sorted(A):
 U=V
 for w in P:U&=~(K[w]|(1<<w))
 if U.bit_count()<95:small+=1;continue
 D.setdefault(U,P)
M=[]
for U in sorted(D,key=lambda u:(-u.bit_count(),u)):
 if not any(U&~z==0 for z in M):M.append(U)
assert all(any(U&~z==0 for z in M) for U in D)
print('pool',idx,len(S),'anchors',len(A),'too small',small,'distinct residuals',len(D),'maximal',len(M),'max residual',max(map(int.bit_count,M),default=0),file=sys.stderr)
# Largest residual first: if positive reconstruct its representative anchor.
with open(sys.argv[3],'w') as f:
 print(len(M),file=f)
 for U in M:
  Q=list(bits(U));print(len(Q),*D[U],*Q,file=f)
Path(sys.argv[4]).write_text(json.dumps(dict(pool=idx,anchors=len(A),small=small,distinct=len(D),maximal=len(M),records=[dict(anchor=D[U],residual_size=U.bit_count()) for U in M])))
