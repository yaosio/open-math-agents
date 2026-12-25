"""Independent direct full guard projection verification of weighted corridor moments."""
exec(open('controlled_corridor_weighted.py').read().split('S=list(combinations')[0])
from collections import defaultdict
from itertools import product
def direct(A,B,goal):
 C=sorted(set(A)&set(B));h=len(C);a=C+[v for v in A if v not in C];b=C+[v for v in B if v not in C]
 gl=lambda S:sum((goal>>v&1)<<i for i,v in enumerate(S))
 ga,gb=gl(a),gl(b);rows=[]
 for u in C:
  x=[v for v in a if v!=u];y=[v for v in b if v!=u];other=[v for v in range(7)if v!=u];G=defaultdict(lambda:(0,0,0))
  for z in range(730):
   if z==729:c=d=9;r=7
   else:
    Q={v:z//3**i%3 for i,v in enumerate(other)};c=sum(Q[v]*3**i for i,v in enumerate(x));d=sum(Q[v]*3**i for i,v in enumerate(y));r=sum(q!=0 for q in Q.values())
   G[c,d]=plus(G[c,d],(1,r,r*r))
  rows.extend([list(G.items())]*2)
 acc=(0,0,0);T=T1 if h==1 else T2
 for Z in product(*rows):
  a=b=0;w=(1,0,0)
  for i,((x,y),z)in enumerate(Z):a+=x*10**i;b+=y*10**i;w=mult(w,z)
  X=tuple(map(int,T[ga][a]));Y=tuple(map(int,T[gb][b]))
  if X[0]and Y[0]:acc=plus(acc,mult(mult(X,Y),w))
 assert mult(acc,whole(2*(1+h)))==joint(h,ga,gb)
for A,B,g in [((0,1,2),(0,3,4),7),((0,1,2),(0,1,3),5)]:
 direct(A,B,g);print('PASS direct joint corridor moments',A,B,g,flush=True)
print('PASS weighted marginal probabilities and unweighted joint moments match prior tables')
