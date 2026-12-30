"""Link the independent full-line orientation variables across 21 5-projections.

A full 4-prefix fiber has three distinct codewords, matching in four
coordinates. Each of its three remaining coordinates is a permutation
of F3, hence affine with slope +/-1 in a common parameter. If coordinate
j is projected in, the hidden pair (k,l) has full-line color true
iff their slopes agree (s=a+b varies, t=a-b constant).
The three pair-agreement signs multiply to +1, so the XOR of the three
Boolean agreement flags is true (one or three true flags).
The full line guards are equivalent because distance >=3 in the
remaining three coordinates requires each coordinate to be distinct.
This links independent line-color extensions without new variables.
"""
import itertools as I,json,sys
from global100_line_intersection_parity import F,ix,lines
L,D=lines();P=list(I.combinations(range(7),5));pidx={S:i for i,S in enumerate(P)}
M=json.load(open(sys.argv[1]));O={(tuple(T),tuple(q)):u for T,q,u in M['occ']};start=int(sys.argv[2]);C=[]
for T in I.combinations(range(7),4):
 for w in I.product(range(3),repeat=4):
  hs=[];g=[]
  for j in range(7):
   if j in T:continue
   S=tuple(sorted(T+(j,)));k=S.index(j);q=w[:k]+(0,)+w[k:];l=D[ix[q],k]
   hs.append(start+405*pidx[S]+l+1)
   if not g:g=[-O[S,F[x]][0] for x in L[l]]
  assert len(hs)==3 and len(g)==3
  for b in I.product(range(2),repeat=3):
   if sum(b)%2==0:C.append(g+[(-h if v else h) for h,v in zip(hs,b)])
assert len(C)==35*81*4
with open(sys.argv[3],'w') as f:
 print('p cnf',start+21*405,len(C),file=f)
 for c in C:print(*c,0,file=f)
# Independent exhaustive slope parity; directly compute transformed s,t
# changes under parameter steps 0->1, 1->2, 2->0, not only algebraic sign.
perms=list(I.permutations(range(3)))
for a,b,c in I.product(perms,repeat=3):
 h=[]
 for u,v in ((a,b),(a,c),(b,c)):
  plus={(x+y)%3 for x,y in zip(u,v)};minus={(x-y)%3 for x,y in zip(u,v)}
  assert sorted((len(plus),len(minus)))==[1,3];h.append(len(plus)==3)
 assert sum(h)%2==1
print('cross-projection full-line parity clauses',len(C),'all216 tail permutations verified')
