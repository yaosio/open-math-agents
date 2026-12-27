"""Exact binary row constraint for R_inside length8 against D10 rank8 non-circuit.
Does not search point sets. One affine dep of D length d; l=10-d isolated
characters must map to pairwise orthogonal weight5 vectors by norm table.
Allowed row candidates represented as 256-bit masks.
"""
from itertools import combinations
from time import monotonic
J={0:[0,2,3,4,5,6,8],2:[1,2,4,5,6,7,8],4:[1,2,3,5,7,8],6:[2,3,6,8],8:[5]}
A={(x,v):sum(1<<g for g in range(256)if (g^v).bit_count() in w)for x,w in J.items()for v in range(256)}
V=[x for x in range(256)if x.bit_count()==5];first=V[0]
# coordinate permutation allows first isolated row to be first weight5 vector.
N=[x for x in V[1:]if (x&first).bit_count()%2==0]
def solve(d,cap=300000):
 l=10-d;r=d-2
 cliques=[(first,)+C for C in combinations(N,l-1)if all((a&b).bit_count()%2==0 for a,b in combinations(C,2))]
 nodes=0;t=monotonic()
 def spans(rows):
  S={0}
  for x in rows:S|={y^x for y in S}
  return S
 for iso in cliques:
  Is=[0]
  for x in iso:Is+=[y^x for y in Is]
  if any(i and y.bit_count() not in J[abs(10-2*i.bit_count())] for i,y in enumerate(Is)):continue
  # g row order permutable among dependent basis vertices, nondecreasing.
  def rec(rows,G,span,last):
   nonlocal nodes
   nodes+=1
   if nodes>cap:return 'limit'
   k=len(rows)
   if k==r:return rows if len(span)>=128 else None
   can=((1<<256)-1)^((1<<last)-1)
   for u,z in enumerate(G):
    wt=(u.bit_count()+1);a=wt+(wt&1)
    for v,y in enumerate(Is):
     X=abs(10-2*(a+v.bit_count()))
     can&=A[X,z^y]
     if not can:return None
   while can:
    m=can&-can;can^=m;g=m.bit_length()-1
    Sp=span|{x^g for x in span}
    if len(Sp)<1<<(l+k):continue
    ans=rec(rows+[g],G+[z^g for z in G],Sp,g)
    if ans is not None:return ans
   return None
  ans=rec([],[0],set(Is),0)
  if ans is not None:
   print(d,'witness/limit',ans,'iso',iso,'nodes',nodes,'time',monotonic()-t,flush=True);return
 print(d,'all excluded',len(cliques),'cliques',nodes,'nodes',monotonic()-t,flush=True)
for d in (4,6,8):solve(d)
