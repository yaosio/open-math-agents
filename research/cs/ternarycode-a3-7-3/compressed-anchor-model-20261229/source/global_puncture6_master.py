"""Global 6D puncture support master. Necessary constraints only; every
100 code has min-distance-3 pair by Singleton (else <=81), omit one of
its differing coordinates and normalize the remaining pair to 000000,
110000. Distance-one pairs and radius-one ball occupancy <=3, plus all nonball K4s.
"""
from itertools import product,combinations
import numpy as np
import sys,json
from cnf_counter import CNF
F=np.array(list(product(range(3), repeat=6)),dtype=np.int8)
D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
N=len(F);C=CNF(N);X=list(range(1,N+1))
C.add(X[0]);C.add(X[324])
if "--triangle" in sys.argv:
 # Unconditional E3>=769 gives sum of all projected degrees >=4614>7*100*6.
 # Some tail has degree>=7; its 12 signed ports force two D2 neighbors
 # sharing a port, a non-full triangle. Normalize this root/triangle.
 C.add(X[270])
 local2=[X[j] for j in np.flatnonzero(D[0]==2)]
 C.add(C.count(local2,8 if "--high" in sys.argv else 7))
 if "--low" in sys.argv:
  C.atmost(local2,7)
  if "--double-root" in sys.argv:
   # If no maximum-degree center has a puncture degree>=8, all max
   # degree16 centers have exactly six7 and one6. There are >=38 of
   # them, since sum degree>=1538. A3(7,4)=33 => a D3 edge among them.
   # Of its 3 differing coords, at least one has degree7 at both ends.
   # Normalize first endpoint root and its shared-port triangle.
   Z=[];double_root={}
   for j in np.flatnonzero(D[0]==2):
    z=C.var();Z.append(z);double_root[int(j)]=z;C.add(-z,X[j])
    q=[X[k] for k in np.flatnonzero(D[j]==2)]
    C.add(-z,C.count(q,7));C.add(-z,-C.count(q,8))
   C.add(*Z)
 # Choose a codeword of maximum D3 degree: 2E3/100>=15.38,
 # hence degree>=16, and averaging its 3*degree over 7 omissions
 # yields some projected degree>=7. Keep the same root for both.
 C.add(C.count([X[j] for j in np.flatnonzero((D[0]==2)|(D[0]==3))],16))
 if "--root-labels" in sys.argv:
  # Mark the weight-three tails whose omitted label is the root label0.
  # These must be a d3 code; only this one color slice is specified here.
  R={int(j):C.var() for j in np.flatnonzero(D[0]==3)}
  for j,r in R.items():C.add(-r,X[j])
  for i,j in combinations(R,2):
   if D[i,j]==2:C.add(-R[i],-R[j])
  if "--low" in sys.argv:
   C.exact_groups([[x] for x in R.values()],9)
   for c in range(6):
    q=[X[j] for j in np.flatnonzero((D[0]==2)&(F[:,c]!=0))]+[r for j,r in R.items() if F[j,c]!=0]
    C.add(C.count(q,6));C.atmost(q,7)
  else:C.add(C.count(local2+list(R.values()),16))
 if "--star" in sys.argv:
  # Any selected root degree>=7 has a 7-neighbor subset containing the
  # normalized triangle. Apply its stabilizer to choose a canonical mask.
  # This is symmetry fixing, not an unconditional literal restriction.
  indicators=[]
  for line in open('/tmp/a373-required-unmarked-stars8.txt' if '--star8' in sys.argv else '/tmp/a373-required-unmarked-stars.txt' if '--unmarked' in sys.argv else '/tmp/a373-puncture6-required-stars.txt'):
   A=list(map(int,line.split()));assert 270 in A and 324 in A and len(A)==(8 if '--star8' in sys.argv else 7)
   z=C.var();indicators.append(z)
   for x in A:
    if x not in (270,324):C.add(-z,X[x])
  C.add(*indicators)
 elif "--two-ports" in sys.argv:
  H=json.load(open('/tmp/a373-puncture6-required-two-ports.json'))
  indicators=[]
  for A in H["three"]+H["four"]:
   z=C.var();indicators.append(z)
   for x in A:C.add(-z,X[x])
  C.add(*indicators)
  with open('/tmp/a373-puncture6-required-branches.txt','w') as f:f.write(' '.join(map(str,indicators))+'\n')
# In each 3x3 tail block (first four trits fixed), pair distance>=2
# forces at most three points, like a partial permutation matrix.
groups=[]
for i in range(0,N,9):
 q=X[i:i+9];C.atmost(q,3)
 groups.append([C.count(q,j) for j in range(1,4)])
C.exact_groups(groups,100)
for i in range(N):
 for j in np.flatnonzero(D[i]==1):
  if j>i:C.add(-X[i],-X[j])
 C.atmost([X[j] for j in np.flatnonzero(D[i]<=1)],3)
print("base",C.n,len(C.C),flush=True)
# All nonball K4s: even/odd parity tetrahedra on binary 3-cubes.
for cc in combinations(range(6),3):
 rest=tuple(j for j in range(6) if j not in cc)
 for rr in product(range(3),repeat=3):
  for pairs in product(list(combinations(range(3),2)),repeat=3):
   for parity in range(2):
    t=[]
    for u in product(range(2),repeat=3):
     if sum(u)%2!=parity:continue
     v=[0]*6
     for j,a in zip(rest,rr):v[j]=a
     for j,a,b in zip(cc,pairs,u):v[j]=a[b]
     idx=0
     for a in v:idx=3*idx+a
     t.append(X[idx])
    C.add(*[-x for x in t])
if "--full" in sys.argv:
 # Exact missing-trit coloring. Selection and label variables separate
 # so the 3x3 projected cardinality grouping is shared.
 Y=[[C.var() for _ in range(3)] for _ in range(N)]
 branch="high" if "--high" in sys.argv else "low" if "--low" in sys.argv else "plain"
 with open('/tmp/a373-puncture6-'+branch+'-yvars.txt','w') as f:
  for row in Y:f.write(' '.join(map(str,row))+'\n')
 if "--margins" in sys.argv:
  # Balanced exact totalizers for the three color class cardinalities,
  # each <=38 (known exact A3(6,3)) and >=24 (100−2*38).
  for c in range(3):
   groups=[[Y[j][c]] for j in range(N)]
   while len(groups)>1:
    groups.sort(key=len);a,b=groups[:2];groups=groups[2:]+[C.merge_unary(a,b,39)]
   g=groups[0];C.add(g[23]);C.add(-g[38])
 for i in range(N):
  C.add(-X[i],*Y[i])
  for y in Y[i]:C.add(-y,X[i])
  for a,b in combinations(Y[i],2):C.add(-a,-b)
 for i in range(N):
  for j in np.flatnonzero(D[i]==2):
   if j>i:
    for c in range(3):C.add(-Y[i][c],-Y[j][c])
 C.add(Y[0][0]);C.add(Y[324][1])
 if "--triangle" in sys.argv:
  root3=[Y[j][c] for j in range(N) for c in range(3) if D[0,j]+(c!=0)==3]
  C.add(C.count(root3,16))
  if "--low" in sys.argv:C.atmost(root3,16)
  if "--max-neighbors" in sys.argv:
   assert "--low" in sys.argv and "--double-root" in sys.argv
   # Enforce the actual max-degree at the two fixed triangle anchors,
   # not just at the normalized root.
   for j,c in ((324,1),(270,2)):
    q=[Y[t][v] for t in range(N) for v in range(3) if D[j,t]+(c!=v)==3]
    C.atmost(q,16)
   # The adjacent second maximal root, guaranteed by the 38>33 argument,
   # has projected degree 7 and therefore 9 same-label d3 tail neighbors.
   # This disjunction fixes its actual full degree, not just projection.
   for j,z in double_root.items():
    for c in (1,2):
     q=[Y[t][c] for t in np.flatnonzero(D[j]==3)]
     C.add(-z,-Y[j][c],C.count(q,9));C.add(-z,-Y[j][c],-C.count(q,10))

  if "--root-pairs" in sys.argv:
   # Exact occupancy of each signed-coordinate pair in root D3 shell.
   # Any two words in a cell have distance<=2, so the selected count
   # is 0/1. Each D3 neighbor contributes exactly 3 such cells.
   F7=np.column_stack((np.repeat(F,3,axis=0),np.tile(np.arange(3),N)))
   cell={};incident=[[] for _ in range(7)]
   rootwords=np.flatnonzero(np.count_nonzero(F7,axis=1)==3)
   for i,j in combinations(range(7),2):
    for a,b in product((1,2),repeat=2):
     q=[Y[int(w)//3][int(w)%3] for w in rootwords[(F7[rootwords,i]==a)&(F7[rootwords,j]==b)]]
     z=C.var();cell[i,j,a,b]=z;incident[i].append(z);incident[j].append(z);C.add(-z,*q)
     for v in q:C.add(-v,z)
   C.add(C.count(list(cell.values()),48))
   if "--low" in sys.argv:
    C.atmost(list(cell.values()),48)
    for q in incident:C.add(C.count(q,12));C.atmost(q,14)
   if "--low-sign" in sys.argv:
    # Symmetry-invariant profile cuts; do not fix two different
    # canonicalizations at once. Each occupied pair cell contributes
    # two incident cells per signed D3 occurrence.
    assert "--low" in sys.argv
    categories={("H",k):[] for k in (1,2,3)}
    categories.update({("L",k):[] for k in range(4)})
    for i in range(7):
     h=C.count(incident[i],14)
     signed=[v for (a,b,u,w),v in cell.items() if (a==i and u==1) or (b==i and w==1)]
     assert len(signed)==12
     exacts={}
     for k in range(7):
      x,y=C.count(signed,2*k),C.count(signed,2*k+1)
      z=C.var();C.add(-z,x);C.add(-z,-y);C.add(z,-x,y);exacts[k]=z
     ids=[]
     for typ,d,ks in (("H",7,(1,2,3)),("L",6,range(4))):
      for k in ks:
       z=C.var();ids.append(z);categories[typ,k].append(z)
       C.add(-z,h if typ=="H" else -h)
       C.add(-z,*set([exacts[k],exacts[d-k]]))
     C.add(*ids)
    from itertools import combinations_with_replacement
    checked=json.load(open('/tmp/a373-low-sign-core-verified.json'))
    extras={tuple(k for i,k in x['core']) for x in checked if x['verified'] and len(x['core'])==7}
    excluded=[]
    for hi in combinations_with_replacement((1,2,3),6):
     for lo in range(4):
      if hi.count(1)>=3 or (hi.count(1)>0 and lo==0) or hi+(lo,) in extras or 48-sum(hi)-lo>34:
       excluded.append(hi+(lo,))
       clause=[]
       for k in (1,2,3):
        q=categories["H",k];n=hi.count(k)
        clause.extend([-C.count(q,n),C.count(q,n+1)])
       clause.append(-C.count(categories["L",lo],1))
       C.add(*clause)
    print("Verified sign-profile exclusions",len(excluded),flush=True)
   if "--major-cuts" in sys.argv:
    # In a signed triple packing of d triples, any set S of ports has
    # pair capacity p = choose(|S|,2) minus same-coordinate pairs.
    # C(a,2)>=2a-3 yields 2*sum_{u in S}deg(u) <=3*d+p.
    # S = the seven majority ports is the strongest simple global cut.
    major=[];port=[]
    for i in range(7):
     sign=[[v for (a,b,u,w),v in cell.items() if (a==i and u==c) or (b==i and w==c)] for c in (1,2)]
     assert all(len(q)==12 for q in sign)
     pp=[[C.count(q,2*k) for k in range(1,7)] for q in sign];port.extend(pp)
     for a,b in zip(*pp):
      z=C.var();C.add(-a,z);C.add(-b,z);C.add(-z,a,b);major.append(z)
    # Every saturated port must meet all 12 non-opposite ports. A port
    # of degree k can meet at most 2k distinct saturated other ports.
    for i in range(14):
     sats=[q[5] for j,q in enumerate(port) if i//2!=j//2]
     for k in range(6):C.add(-C.count(sats,2*k+1),port[i][k])
    if "--low" in sys.argv:C.atmost(major,34)
    else:
     for d in range(16,29):
      # d is upper bound on shell size (so exact d triggers its inequality).
      limit=(3*d+21)//2
      if limit<42:C.add(C.count(root3,d+1),-C.count(major,limit+1))
    if "--all-subset-cuts" in sys.argv:
     # Exact dynamic programming of the strongest subset degree sum
     # given k ports and p complete opposite-coordinate pairs.
     # Unary DP values are maxima; max(a,b,c) threshold is OR of thresholds.
     Dp={(0,0):[]}
     for i in range(7):
      one=major[6*i:6*i+6]
      two=C.merge_unary(port[2*i],port[2*i+1],12)
      nd={}
      for (k,p),u in Dp.items():
       for key,v in [((k,p),u),((k+1,p),C.merge_unary(u,one,6*(k+1))),((k+2,p+1),C.merge_unary(u,two,6*(k+2)))]:
        nd.setdefault(key,[]).append(v)
      Dp={}
      for key,opts in nd.items():
       q=[]
       for t in range(max(map(len,opts))):
        vs=list({v[t] for v in opts if len(v)>t})
        if len(vs)==1:q.append(vs[0]);continue
        z=C.var();C.add(-z,*vs)
        for v in vs:C.add(-v,z)
        q.append(z)
       Dp[key]=q
     for (k,p),q in Dp.items():
      pairs=k*(k-1)//2-p
      for d in ([16] if "--low" in sys.argv else range(16,29)):
       limit=min(d+pairs,(3*d+pairs)//2)
       if limit<len(q):C.add(C.count(root3,d+1),-q[limit])
    if "--rank-cuts" in sys.argv:
     # Top-k degrees: sum of top k ranks equals sum_{r=1..6} min(k,N_r),
     # where N_r counts ports with degree>=r. The all-subset inequalities
     # hold even if we relax capacity by ignoring opposite-port pairs.
     K=[[C.count([q[r] for q in port],j) for j in range(1,15)] for r in range(6)]
     for k in range(2,13):
      q=[x for row in K for x in row[:k]];p=k*(k-1)//2
      for d in ([16] if "--low" in sys.argv else range(16,29)):
       limit=min(d+p,(3*d+p)//2)
       if limit>=6*k:continue
       guard=C.count(root3,d+1)
       C.add(guard,-C.count(q,limit+1))

   C.add(C.count(incident[6],16 if '--high' in sys.argv else 14))
   if "--low" in sys.argv:C.atmost(incident[6],14)
   # Full row/column in the pair sign matrix equals a mixed D3
   # triangle incident to root; >=12 at root degree>=16.
   Q=[]
   for i,j in combinations(range(7),2):
    for a,b in [(cell[i,j,1,1],cell[i,j,1,2]),(cell[i,j,2,1],cell[i,j,2,2]),(cell[i,j,1,1],cell[i,j,2,1]),(cell[i,j,1,2],cell[i,j,2,2])]:
     z=C.var();C.add(-z,a);C.add(-z,b);C.add(z,-a,-b);Q.append(z)
   C.add(C.count(Q,12))
 if "--anchor-zdd" in sys.argv:
  # Exact shared-prefix/suffix monotone decision diagram of the same
  # normalized labeled anchor family; verified by full path expansion.
  assert "--triangle" in sys.argv
  C.add(Y[270][2])
  J=json.load(open('/tmp/a373-'+branch+'-anchor-zdd.json'));Z=[-C.true,C.true]
  for w,lo,hi in J['nodes'][2:]:
   a,b=Z[lo],Z[hi];x=Y[w//3][w%3];z=C.var();Z.append(z)
   # z <=> a OR (x AND b), exact equivalence.
   C.add(-z,a,x);C.add(-z,a,b);C.add(-a,z);C.add(-x,-b,z)
  C.add(Z[J['root']]);print("ZDD anchor nodes",len(Z)-2,flush=True)
 elif "--labeled" in sys.argv:
  # Exhaustive eight-word full anchors, normalized omitted root color0
  # and fixed word 324 color1 (global swap of the other two colors).
  Z=[]
  for A in json.load(open('/tmp/a373-required-labeled-anchors8.json' if '--high' in sys.argv else '/tmp/a373-required-labeled-anchors.json')):
   assert len(A)==(9 if '--high' in sys.argv else 8) and 0 in A
   anchor=next(w for w in A if w//3==324)
   flip=anchor%3==2;z=C.var();Z.append(z)
   for w in A:
    c=w%3
    if flip and c:c=3-c
    C.add(-z,Y[w//3][c])
  C.add(*Z)
  with open('/tmp/a373-puncture6-'+branch+'-labeled-branches.txt','w') as f:f.write(' '.join(map(str,Z))+'\n')
  print("full anchor branches",len(Z),flush=True)
 C.dump('/tmp/a373-puncture6-'+branch+'-zdd-master.cnf' if '--anchor-zdd' in sys.argv else '/tmp/a373-puncture6-'+branch+'-all-subset-master.cnf' if '--all-subset-cuts' in sys.argv else '/tmp/a373-puncture6-low-full-two-max-master.cnf' if '--max-neighbors' in sys.argv else '/tmp/a373-puncture6-'+branch+'-full-major-master.cnf' if '--major-cuts' in sys.argv else '/tmp/a373-puncture6-low-full-sign-master.cnf' if '--low-sign' in sys.argv else '/tmp/a373-puncture6-high-full-pairs-master.cnf' if '--high' in sys.argv and '--root-pairs' in sys.argv else '/tmp/a373-puncture6-low-full-pairs-master.cnf' if '--low' in sys.argv and '--root-pairs' in sys.argv else '/tmp/a373-puncture6-labeled-full-master.cnf' if '--labeled' in sys.argv else '/tmp/a373-puncture6-full-master.cnf')
elif "--orient" in sys.argv:
 # Color difference along each oriented d2 edge is ±1 modulo3.
 # A triangle's three cyclic differences must have identical sign.
 # Consistency of these signs is necessary; no full global coloring assumed.
 E={(i,j):C.var() for i in range(N) for j in np.flatnonzero(D[i]==2) if i<j}
 ntri=0
 for i,j in E:
  for k in np.flatnonzero((D[i]==2)&(D[j]==2)):
   if k<=j:continue
   ntri+=1
   # Directed cycle i->j->k->i. Variables point from smaller to larger.
   a,b,c=E[i,j],E[j,k],-E[i,k];guard=(-X[i],-X[j],-X[k])
   C.add(*guard,-a,b);C.add(*guard,a,-b)
   C.add(*guard,-a,c);C.add(*guard,a,-c)
 with open('/tmp/a373-puncture6-orientation-edges.txt','w') as f:
  for (i,j),v in E.items():f.write(f'{i} {j} {v}\n')
 print("triangle signs",len(E),ntri,flush=True)
 C.dump('/tmp/a373-puncture6-oriented-master.cnf')
else:C.dump('/tmp/a373-puncture6-double-root-master.cnf' if '--double-root' in sys.argv else '/tmp/a373-puncture6-low-root-master.cnf' if '--low' in sys.argv else '/tmp/a373-puncture6-high-root-master.cnf' if '--high' in sys.argv else '/tmp/a373-puncture6-unmarked-star-master.cnf' if '--star' in sys.argv and '--unmarked' in sys.argv else '/tmp/a373-puncture6-star-master.cnf' if '--star' in sys.argv else '/tmp/a373-puncture6-two-port-master.cnf' if '--two-ports' in sys.argv else '/tmp/a373-puncture6-triangle-master.cnf' if '--triangle' in sys.argv else '/tmp/a373-puncture6-grouped-master.cnf')
print('vars',C.n,'clauses',len(C.C),flush=True)
