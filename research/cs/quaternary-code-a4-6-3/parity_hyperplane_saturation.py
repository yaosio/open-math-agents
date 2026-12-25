"""For the length-7 d=3 lift of the all-five-coordinate parity hyperplane:
a missing prefix has ten neighbors and only nine available two-symbol labels.
With one removed old prefix r, both additions must neighbor r.
Translate r to zero. By coordinate permutations and symbol flips fixing
0 and preserving parity, the two additions have only two position types.
Test local neighborhoods or full projected set with exact SAT.
"""
from itertools import product,combinations
from pathlib import Path
from pysat.solvers import Solver
import time,sys
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
P=[''.join(w)for w in product('0123',repeat=5)if sum(int(a)&1 for a in w)%2==0]
P.remove('00000')
for typ,U in [('different',['10000','01000'])]:
 for mode in ['full']:
  V=U+[p for p in P if mode=='full' or min(D(p,u)for u in U)<= (1 if mode=='near' else 2)]
  print(typ,mode,'vertices',len(V),flush=True)
  def x(i,j,a):return 24*i+4*j+a+1
  def y(i,a,b):return 24*i+8+4*a+b+1
  E=[]
  for i in range(len(V)):
   for j in range(2):
    v=[x(i,j,a)for a in range(4)];E.append(v);E.extend([-a,-b]for a,b in combinations(v,2))
   for a in range(4):
    for b in range(4):
     z=y(i,a,b);E.extend([[-z,x(i,0,a)],[-z,x(i,1,b)],[z,-x(i,0,a),-x(i,1,b)]])
  for i,w in enumerate(V):
   for j,v in enumerate(V[:i]):
    r=D(w,v)
    if r==1:E.extend([-x(i,k,a),-x(j,k,a)]for k in range(2)for a in range(4))
    elif r==2:E.extend([-y(i,a,b),-y(j,a,b)]for a in range(4)for b in range(4))
  E.extend([[x(0,0,0)],[x(0,1,0)]])
  cases=[(1,1)]if typ=='same'else[(1,1),(1,0)]
  start=time.monotonic()
  with Solver(name='cadical195',bootstrap_with=E)as s:
   results=[]
   for a,b in cases:
    # Each new vertex has exactly nine old neighbors. Their labels
    # exhaust the 3x3 allowed labels, so encode the implied positive clauses.
    # Guard with the label of the second new word (first label fixed).
    for i,(aa,bb) in enumerate(((0,0),(a,b))):
     N=[j for j,v in enumerate(V) if j>=2 and D(V[i],v)==1]
     assert len(N)==9
     for p in range(4):
      for q in range(4):
       if p!=aa and q!=bb:
        s.add_clause(([-x(1,0,a),-x(1,1,b)] if i==1 else [])+[y(j,p,q)for j in N])
    s.conf_budget(150000);r=s.solve_limited(assumptions=[x(1,0,a),x(1,1,b)],expect_interrupt=True);results.append(r)
    print(typ,mode,'label',a,b,'SAT',r,'seconds',time.monotonic()-start,flush=True)
    if r and mode=='full':
     z=set(s.get_model());C=[v+''.join(str(next(a for a in range(4)if x(i,j,a)in z))for j in range(2))for i,v in enumerate(V)]
     assert len(C)==513 and all(D(a,b)>=3 for a,b in combinations(C,2));Path('answer-7-3-parity-hyperplane.txt').write_text('\n'.join(C)+'\n');print('FOUND');sys.exit()
   if all(r is False for r in results):break
