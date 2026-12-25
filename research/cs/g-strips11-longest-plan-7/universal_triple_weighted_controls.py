"""Direct full-guard projection moment verification for several overlaps."""
exec(open('universal_triple_weighted_moment.py').read().split('B=[(x,y)')[0])
from collections import defaultdict
from itertools import product
def direct(A,B):
 va,pa=A;vb,pb=B;C=sorted(set(va)&set(vb));h=len(C);rows=[]
 for v in C:
  x=local_vs(A,C,v);y=local_vs(B,C,v);other=[i for i in range(7)if i!=v];G=defaultdict(lambda:(0,0,0))
  for z in range(730):
   if z==729:a=b=27;r=7
   else:
    d={i:z//3**k%3 for k,i in enumerate(other)};a=sum(d[i]*3**k for k,i in enumerate(x));b=sum(d[i]*3**k for k,i in enumerate(y));r=sum(q!=0 for q in d.values())
   G[a,b]=plus(G[a,b],(1,r,r*r))
  rows.extend([list(G.items())]*2)
 acc=(0,0,0)
 for zz in product(*rows):
  x=y=0;w=(1,0,0)
  for i,((a,b),t)in enumerate(zz):x+=a*28**i;y+=b*28**i;w=mult(w,t)
  X=tuple(map(int,T[h][x]));Y=tuple(map(int,T[h][y]))
  if X[0]and Y[0]:acc=plus(acc,mult(mult(X,Y),w))
 return mult(acc,whole(2*(1+h)))
for A,B in [(((0,1,2),3),((0,4,5),6)),(((0,1,2),3),((0,3,4),5)),(((0,1,2),3),((0,1,3),2))]:
 d=direct(A,B);assert d==joint(A,B),(A,B,d,joint(A,B))
 print('PASS direct full-guard joint moments',A,B,flush=True)
# Independent marginal table replay by summing first-four shared-row
# projections with their raw full-guard moments.
w=[]
for z in range(28):
 if z==27:w.append((1,7,49))
 else:w.append(free(3,sum(z//3**i%3!=0 for i in range(3))))
acc=(0,0,0)
for index,t in enumerate(T[2]):
 if not t[0]:continue
 q=index;v=tuple(map(int,t))
 for _ in range(4):v=mult(v,w[q%28]);q//=28
 acc=plus(acc,v)
assert acc==single
print('PASS independent conditional marginal moments match slice-histogram moments',flush=True)
