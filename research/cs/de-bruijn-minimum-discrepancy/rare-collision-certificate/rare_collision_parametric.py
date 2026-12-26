"""Finite, order-independent analysis of two rare-head checksum repairs.
All tests exact integer arithmetic; necessary conditions only.
"""
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
K=5
def add(a,q):return (a+q)%K
def lift(a,I):
 return next((x for x in range(I,I+4) if x%5==a),None)
def subss(s):
 return [frozenset(x for i,x in enumerate(s) if m>>i&1) for m in range(1<<len(s))]
@lru_cache(None)
def orders(S):
 pairs=list(combinations(sorted(S),2))
 return [R for R in [frozenset(e for (a,b),t in zip(pairs,ts) for e in ([(a,b)] if t==0 else [(b,a)] if t==1 else [(a,b),(b,a)])) for ts in product(range(3),repeat=len(pairs))] if order_possible(S,R)]
def order_possible(S,R):
 # Each letter has a first and last position; allow distinct endpoints
 # even if it occurs once (replace by two adjacent copies).
 edges={((a,0),(a,1)) for a in S}
 for a,b in product(S,repeat=2):
  if a==b:continue
  if (a,b) in R:edges.add(((a,0),(b,1)))
  else:edges.add(((b,1),(a,0)))
 return not cycle(set(),edges)
def cat(blocks):
 S=set();R=set()
 for T,E in blocks:
  R.update(E);R.update((a,b) for a in S for b in T if a!=b);S.update(T)
 return S,R
def singleton(a):return {a},set()
def tr(B,q):
 S,R=B;return {add(a,q) for a in S},{(add(a,q),add(b,q))for a,b in R}
def bad(B):
 S,R=B;return set(a for a in range(5) if a not in S and (add(a,-1),add(a,1)) not in R)
def ordered(B,I):
 S,R=B;return ((I+3)%5,I%5) not in R
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def in_cone(t,V):
 if t==(0,0):return True
 if any(cross(v,t)==0 and dot(v,t)>0 for v in V):return True
 for a,b in combinations(V,2):
  d=cross(a,b)
  if d and cross(t,b)*d>=0 and cross(a,t)*d>=0:return True
 return False
def unbounded(V):
 return {i for i,v in enumerate(V) if in_cone((-v[0],-v[1]),V[:i]+V[i+1:])}
def cycle(nodes,edges):
 # Directed cycle with >=2 distinct symbols.
 for a,b in edges:
  reached={b}
  while True:
   T=reached|{y for x,y in edges if x in reached}
   if a in T:return True
   if T==reached:break
   reached=T
 return False
def total_bound(V,U,target):
 bounded=[v for i,v in enumerate(V)if i not in U]
 if not bounded:return 0
 # Nonnegative dual with positive score on every bounded type.
 # Include mandatory occurrence of each type, then bound extras.
 base=(sum(v[0]for v in V),sum(v[1]for v in V))
 rest=target[0]-base[0],target[1]-base[1]
 opts=[]
 for u in product(range(-8,9),repeat=2):
  if any(dot(u,w)<0 for w in V):continue
  den=min(dot(u,v)for v in bounded)
  if den>0:opts.append(len(bounded)+dot(u,rest)//den)
 assert opts,(V,U,target)
 return min(opts)
def longest(nodes,edges):
 if not nodes:return 0
 def dfs(a,seen):
  return max([1]+[1+dfs(b,seen|{b})for x,b in edges if x==a and b not in seen])
 return max(dfs(x,{x})for x in nodes)
from fractions import Fraction
def rank(cols):
 if not cols:return 0
 mat=[[Fraction(x)for x in row]for row in zip(*cols)]
 rr=0
 for j in range(len(cols)):
  pivot=next((i for i in range(rr,len(mat))if mat[i][j]),None)
  if pivot is None:continue
  mat[rr],mat[pivot]=mat[pivot],mat[rr]
  p=mat[rr][j];mat[rr]=[x/p for x in mat[rr]]
  for i in range(len(mat)):
   if i!=rr:
    p=mat[i][j];mat[i]=[x-p*y for x,y in zip(mat[i],mat[rr])]
  rr+=1
  if rr==len(mat):break
 return rr
PATTERNS=set();DEG=Counter()
def max_runs_case(b,c,q,I,J,A,B,S,T,R,E,types,V,target,U,limit,BD):
 # Search run patterns, not words. Lower bounds on each count are
 # the number of runs already selected (at least one per support).
 # Remaining nonnegative multiplicities must satisfy two mean equations.
 # All possible run patterns have bounded length by the preceding proof.
 ind={t:i for i,t in enumerate(types)}
 @lru_cache(None)
 def possible(counts):
  base=[max(1,x) for x in counts]
  rest=tuple(target[j]-sum(base[i]*v[j] for i,v in enumerate(V)) for j in range(2))
  return in_cone(rest,V)
 best=-1;vis=0
 def visit(z,w,seen,rel,counts,prev_P=(),e0=0,e1=0):
  nonlocal best,vis
  vis+=1
  support,required=(S,R)if z==0 else (T,E)
  if seen==support and rel==required:
   if z==0:
    visit(1,(),frozenset(),frozenset(),counts,w,e0,e1)
   else:
    F=(A%5,)+prev_P+(c,)+w
    G=(B%5,)+tuple(add(a,q)for a in w)+(add(b,1+q),)+tuple(add(a,1+q)for a in prev_P)
    if sum(abs(lift(a,I)-lift(d,I))>2 for a,d in zip(F,F[1:]))<=1 and sum(abs(lift(a,J)-lift(d,J))>2 for a,d in zip(G,G[1:]))<=1:
     nz=(F[-1]-F[0]-1)%5!=0
     changes=int(nz)+sum(a!=d for a,d in zip(F,F[1:]))
     best=max(best,changes)
     runs=tuple((0,a)for a in prev_P)+tuple((1,a)for a in w)
     cols=[(1,)+V[ind[t]]for t in runs if ind[t]in U]
     degree=len(cols)-rank(cols)
     DEG[degree]+=1
     bounded=tuple(types[i] for i in range(len(types))if i not in U)
     PATTERNS.add((b,c,q,I,J,A,B,prev_P,w,bounded,degree,BD))
  if len(w)+len(prev_P)>=limit+2:return
  for a in support:
   if w and a==w[-1]:continue
   rr=rel|{(d,a)for d in seen if a!=d}
   if not rr<=required:continue
   if w:
    d=w[-1];f0=int(abs(lift(a,I)-lift(d,I))>2);f1=int(abs(lift(add(a,q+1-z),J)-lift(add(d,q+1-z),J))>2)
   else:f0=f1=0
   if e0+f0>1 or e1+f1>1:continue
   ii=ind[z,a];C=list(counts);C[ii]+=1;C=tuple(C)
   if not possible(C):continue
   visit(z,w+(a,),seen|{a},rr,C,prev_P,e0+f0,e1+f1)
 visit(0,(),frozenset(),frozenset(),(0,)*len(types))
 return best,vis
def run():
 stat=Counter(); residual=[];maxbounded=0;maxchanges=0;bounds=Counter();sharp=Counter();visits=0
 # Same cut r=0 is handled separately.
 for b,c,q,I,J in product(range(5),range(5),range(5),(-1,0),(-1,0)):
  if c in (b,add(b,1)):continue
  x=lift(c,I);y=lift(add(b,1+q),J)
  if x is None or y is None:continue
  P=[a for a in range(5) if a not in (b,add(c,-1)) and lift(a,I)!=None and lift(add(a,1+q),J)!=None]
  Q=[a for a in range(5) if a not in (b,c) and lift(a,I)!=None and lift(add(a,q),J)!=None]
  for S,T in product(subss(P),subss(Q)):
   types=[(0,a)for a in sorted(S)]+[(1,a)for a in sorted(T)]
   V=[(lift(a,I)-1,lift(add(a,q+1-z),J)-1) for z,a in types]
   U=unbounded(V)
   for A,B in product(range(I,I+4),range(J,J+4)):
    if A%5==b or B%5==add(c,q):continue
    target=(2-A-x,2-B-y)
    minvec=(sum(v[0]for v in V),sum(v[1]for v in V))
    rest=(target[0]-minvec[0],target[1]-minvec[1])
    if not in_cone(rest,V):continue
    stat['feasible supports']+=1
    BD=total_bound(V,U,target)
    maxbounded=max(maxbounded,BD)
    for R,E in product(orders(S),orders(T)):
     Pblk,Qblk=(S,R),(T,E)
     tail1=cat([Pblk,singleton(c),Qblk])
     tail2=cat([tr(Qblk,q),singleton(add(b,1+q)),tr(Pblk,1+q)])
     # Rare helper must fill a bad letter; source must not be free.
     bad1=bad(tail1);bad2=bad(tail2)
     if b not in bad1 or add(c,q) not in bad2:continue
     if bad(cat([singleton(b),tail1])) or bad(cat([singleton(add(c,q)),tail2])):continue
     F=cat([singleton(A%5),tail1]);G=cat([singleton(B%5),tail2])
     if not bad(F) or not bad(G):continue
     if not ordered(F,I) or not ordered(G,J):continue
     stat['valid relation configs']+=1
     paths=[]
     for z,rel in ((0,R),(1,E)):
      nodes={a for i,(zz,a) in enumerate(types) if i in U and zz==z}
      edges={(a,d)for a,d in rel if a in nodes and d in nodes and abs(lift(a,I)-lift(d,I))<=2 and abs(lift(add(a,q+1-z),J)-lift(add(d,q+1-z),J))<=2}
      paths.append(longest(nodes,edges))
      if cycle(nodes,edges):
       residual.append((b,c,q,I,J,A,B,sorted(S),sorted(T),sorted(R),sorted(E),sorted(nodes),sorted(edges),z,BD))
       stat['cycle']+=1
     # Up to B bounded positions and two exceptional internal edges.
     # At most max(path lengths) runs per remaining piece.
     # Four joins (head, c, wrap) are safely overcounted by 5.
     changes=2*BD+2+5+max(0,max(paths)-1)*(BD+4)
     maxchanges=max(maxchanges,changes);bounds[changes]+=1
     best,vis=max_runs_case(b,c,q,I,J,A,B,S,T,R,E,types,V,target,U,changes,BD)
     sharp[best]+=1;visits+=vis
 print(stat,'max bounded count',maxbounded,'residual',len(residual),'max changes',maxchanges,'bound hist',sorted(bounds.items()),'run bound hist',sorted(sharp.items()),'DFS visits',visits)
 for r in residual[:30]:print(r)
 assert not residual and max(sharp)<=10
def same_cut():
 stat=Counter();maxB=0;maxchanges=0
 for b,q,I,J in product(range(5),range(1,5),(-1,0),(-1,0)):
  S0=[a for a in range(5) if a!=b and lift(a,I)!=None and lift(add(a,q),J)!=None]
  for S in subss(S0):
   types=sorted(S);V=[(lift(a,I)-1,lift(add(a,q),J)-1)for a in types]
   U=unbounded(V)
   for A,B in product(range(I,I+4),range(J,J+4)):
    if A%5==b or B%5==add(b,q):continue
    target=(1-A,1-B)
    base=(sum(v[0]for v in V),sum(v[1]for v in V))
    if not in_cone((target[0]-base[0],target[1]-base[1]),V):continue
    BD=total_bound(V,U,target);maxB=max(maxB,BD)
    for R in orders(S):
     T=S,R;T2=tr(T,q)
     if b not in bad(T) or bad(cat([singleton(b),T])):continue
     F=cat([singleton(A%5),T]);G=cat([singleton(B%5),T2])
     if not bad(F) or not bad(G) or not ordered(F,I) or not ordered(G,J):continue
     stat['valid configs']+=1
     nodes={a for i,a in enumerate(types)if i in U}
     edges={(a,d)for a,d in R if a in nodes and d in nodes and abs(lift(a,I)-lift(d,I))<=2 and abs(lift(add(a,q),J)-lift(add(d,q),J))<=2}
     if cycle(nodes,edges):
      stat['cycle']+=1; print('same cut residual',b,q,I,J,A,B,S,R)
     changes=2*BD+2+2+max(0,longest(nodes,edges)-1)*(BD+3)
     maxchanges=max(maxchanges,changes)
 print('same cut',stat,'max bounded',maxB,'max changes',maxchanges)
 assert not stat['valid configs']
if __name__=='__main__':
 run();same_cut()
 print('collision patterns',len(PATTERNS),'unbounded free dimensions',sorted(DEG.items()))
 assert max(DEG)<=3
 import json
 json.dump(sorted(PATTERNS),open('rare_collision_patterns.json','w'))
