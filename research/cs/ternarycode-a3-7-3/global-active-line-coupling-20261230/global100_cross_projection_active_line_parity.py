"""Global edge-color coupling applies to EVERY 4-prefix fiber >=2.
A size2 fiber gives one visible D1 edge in each of three projections,
and size3 a monochrome triangle. Each pair's nonzero mod3 differences
in all 3 deleted coordinates give pair agreement bits (true iff same
sign); their XOR is true. Existing count>=2 guard suffices. At an
occupied projection point each active line contributes >=1 neighbor;
full line contributes exactly2. Each color has at most2 distinct
neighbors. Three active intersecting lines cannot all share color;
a full+active line pair must differ. Use existing exact count bits for
4-prefix cells. No new variables beyond previously allocated line IDs.
"""
import itertools as I,json,sys
from global100_line_intersection_parity import F,ix,lines
L,D=lines();P=list(I.combinations(range(7),5));pidx={S:i for i,S in enumerate(P)}
M=json.load(open(sys.argv[1]));O={(tuple(T),tuple(q)):u for T,q,u in M['occ']};start=int(sys.argv[2]);C=[]
def line(S,x,j):
 l=D[ix[x],j];T=S[:j]+S[j+1:];q=x[:j]+x[j+1:];u=O[T,q];assert len(u)==3
 return start+405*pidx[S]+l+1,u[1],u[2]
for T in I.combinations(range(7),4):
 for w in I.product(range(3),repeat=4):
  hs=[];guard=O[T,w][1]
  for j in range(7):
   if j in T:continue
   S=tuple(sorted(T+(j,)));k=S.index(j);q=w[:k]+(0,)+w[k:]
   h,a,f=line(S,q,k);assert a==guard;hs.append(h)
  for b in I.product(range(2),repeat=3):
   if sum(b)%2==0:C.append([-guard]+[(-h if v else h) for h,v in zip(hs,b)])
assert len(C)==35*81*4
cross=len(C)
for S in P:
 for x in F:
  h=[line(S,x,j) for j in range(5)];X=O[S,x][0]
  for j,k in I.combinations(range(5),2):
   a,A,FJ=h[j];b,B,FK=h[k]
   # If FJ holds, x occupied automatically. B implies another neighbor.
   for f,g in ((FJ,B),(FK,A)):C.extend([[-f,-g,a,b],[-f,-g,-a,-b]])
  for j,k,l in I.combinations(range(5),3):
   a,A,_=h[j];b,B,_=h[k];c,D0,_=h[l]
   C.extend([[-X,-A,-B,-D0,a,b,c],[-X,-A,-B,-D0,-a,-b,-c]])
with open(sys.argv[3],'w') as f:
 print('p cnf',start+21*405,len(C),file=f)
 for c in C:print(*c,0,file=f)
# All pairs of three-coordinate words at componentwise distance3:
# transformed sign bits at every hidden pair have odd parity.
Q=list(I.product(range(3),repeat=3));n=0
for a,b in I.combinations(Q,2):
 if any(x==y for x,y in zip(a,b)):continue
 delta=[(x-y)%3 for x,y in zip(a,b)]
 bits=[delta[j]==delta[k] for j,k in I.combinations(range(3),2)]
 assert sum(bits)%2==1;n+=1
print('active line cross clauses',cross,'local clauses',len(C)-cross,'total',len(C),'pair test',n)
