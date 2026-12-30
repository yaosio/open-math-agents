"""Exact pair compatibility of one-five 34 sections, with 0 or 1 low2.
Compute the full marked-cell equality signature, not merely number overlaps.
Columns are the two fixed axes (A,B), followed by unordered residual axes;
rows are A high, A low (if present), B high, B low (if present).
"""
from collections import Counter, defaultdict
from itertools import combinations, product
import sys,json
W=list(product(range(3),repeat=6))
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
def rhist(C,r):return tuple(sorted(hd(x,r) for x in C))
def invari(C):return tuple(sorted(hd(x,y) for x,y in combinations(C,2)))
def profile(C,r):
 dist=[hd(x,r) for x in C]
 return tuple(tuple(tuple(sorted(d for x,d in zip(C,dist) if x[i]==a)) for a in range(3)) for i in range(5))
def rootkey(P,r):return tuple(sorted((P[k][r[k]],*sorted(P[k][b] for b in range(3) if b!=r[k])) for k in range(5)))
def canoncol(vals):
 d={};return tuple(-1 if x is None else d.setdefault(x,len(d)) for x in vals)
def sig(rows):
 col=[canoncol([R.get(i) for R in rows]) for i in range(7)]
 return tuple(col[:2]+sorted(col[2:]))
O=[];roots=defaultdict(list);type_dirty=[]
for fname in sys.argv[1:3]:
 for l in open(fname):
  idx=len(type_dirty);A=[W[int(x)] for x in l.split()]
  assert len(A)==len(set(A))==34 and min(hd(x,y) for x,y in combinations(A,2))>=3
  hi=[];lo=[]
  for i,j in combinations(range(6),2):
   C=Counter((x[i],x[j]) for x in A)
   assert len(C)==9 and min(C.values())>=2 and max(C.values())<=5
   hi.extend({i:a,j:b} for (a,b),n in C.items() if n==5)
   lo.extend({i:a,j:b} for (a,b),n in C.items() if n==2)
  assert len(hi)==1 and len(lo)==int(fname==sys.argv[2]);type_dirty.append(len(lo))
  mark=hi+lo
  for i in range(6):
   for a in range(3):
    proj=lambda x:x[:i]+x[i+1:]
    C=sorted(proj(x) for x in A if x[i]==a)
    D=frozenset(proj(x) for x in A if x[i]!=a)
    inv=invari(C);oi=len(O)
    # Mark entries on removed coordinate renamed -1, and normalized fixed value to zero.
    M=tuple({(-1 if j==i else j-(j>i)):((v-a)%3 if j==i else v) for j,v in R.items()} for R in mark)
    O.append((idx,i,a,C,D,M,inv))
    for r in C:
     P=profile(C,r);roots[(inv,rhist(C,r),rootkey(P,r))].append((oi,r,P))
edges=Counter();aligns=Counter();good=Counter()
for oi,(idx,i,a,C,D,M,inv) in enumerate(O):
 r=C[0];PC=profile(C,r);ac=rootkey(PC,r)
 for oj,s,PE in roots[(inv,rhist(C,r),ac)]:
  idx2,j,b,E,F,N,_=O[oj]
  if not (type_dirty[idx] or type_dirty[idx2]):continue
  target=set(E);opts=[]
  for k in range(5):
   choices=[]
   for h in range(5):
    if PC[k][r[k]]!=PE[h][s[h]]:continue
    left=[v for v in range(3) if v!=r[k]];right=[v for v in range(3) if v!=s[h]]
    for vs in (right,right[::-1]):
     if any(PC[k][x]!=PE[h][y] for x,y in zip(left,vs)):continue
     m=[None]*3;m[r[k]]=s[h]
     for x,y in zip(left,vs):m[x]=y
     choices.append((h,tuple(m)))
   opts.append(choices)
  order=sorted(range(5),key=lambda k:len(opts[k]));maps=[None]*5
  def go(depth,used):
   if depth<5:
    k=order[depth]
    for h,m in opts[k]:
     if used>>h&1:continue
     maps[k]=(h,m);go(depth+1,used|(1<<h))
    return
   def apply(x):
    z=[0]*5
    for k,(h,m) in enumerate(maps):z[h]=m[x[k]]
    return tuple(z)
   if any(apply(x) not in target for x in C):return
   z=(type_dirty[idx],type_dirty[idx2]);aligns[z]+=1
   if any(apply(x) in F for x in D):return
   good[z]+=1
   # A fixed axis0, B fixed axis1; residual coordinates in B's orientation.
   AA=[]
   for Q in M:
    R={0:0}
    for k,v in Q.items():
     if k==-1:R[1]=v
     else:R[2+maps[k][0]]=maps[k][1][v]
    AA.append(R)
   BB=[]
   for Q in N:
    R={1:0}
    for k,v in Q.items():R[0 if k==-1 else 2+k]=v
    BB.append(R)
   edges[(idx,idx2,sig(AA+BB))]+=1
  go(0,0)
print('types',Counter(type_dirty),'orientations',len(O),'alignments',aligns,'compatible',good)
for (i,j,z),n in sorted(edges.items()):print('edge',i,j,json.dumps(z,separators=(',',':')),n)
