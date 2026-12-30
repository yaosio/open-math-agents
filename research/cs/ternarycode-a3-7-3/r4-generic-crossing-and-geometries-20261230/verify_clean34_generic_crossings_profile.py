"""Independent frequency-root backtracking replay of all clean34 crossings.
No monomial-permutation hash from the primary implementation is used.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
import sys
W=list(product(range(3),repeat=6))
def hd(a,b): return sum(x!=y for x,y in zip(a,b))
def rhist(C,r):return tuple(sorted(hd(x,r) for x in C))
def axis_counts(C):return [Counter(x[i] for x in C) for i in range(5)]
def profile(C,r):
 dist=[hd(x,r) for x in C]
 return tuple(tuple(tuple(sorted(d for x,d in zip(C,dist) if x[i]==a)) for a in range(3)) for i in range(5))
def rootkey(P,r):return tuple(sorted((P[k][r[k]],*sorted(P[k][b] for b in range(3) if b!=r[k])) for k in range(5)))
def invari(C):return tuple(sorted(hd(x,y) for x,y in combinations(C,2)))
O=[];roots=defaultdict(list)
for idx,l in enumerate(open(sys.argv[1])):
 A=[W[int(x)] for x in l.split()]
 assert len(A)==len(set(A))==34 and min(hd(x,y) for x,y in combinations(A,2))>=3
 marks=[]
 for i,j in combinations(range(6),2):
  C=Counter((x[i],x[j]) for x in A)
  assert len(C)==9 and min(C.values())>=3 and max(C.values())<=5
  marks.extend(((i,a),(j,b)) for (a,b),n in C.items() if n==5)
 assert len(marks)==1
 mark=dict(marks[0])
 for i in range(6):
  for a in range(3):
   proj=lambda x:x[:i]+x[i+1:]
   C=sorted(proj(x) for x in A if x[i]==a)
   D=frozenset(proj(x) for x in A if x[i]!=a)
   cnt=axis_counts(C); inv=invari(C)
   M={j-(j>i):v for j,v in mark.items() if j!=i}
   f=0 if i not in mark else (1 if mark[i]==a else 2)
   oi=len(O); O.append((idx,i,a,C,D,cnt,M,f,inv))
   for r in C:
    # Rooted axis frequency multiset is invariant under monomial isometries.
    P=profile(C,r);ac=rootkey(P,r)
    roots[(inv,rhist(C,r),ac)].append((oi,r,P))
assert len(O)==1656
hist=Counter();edges=Counter();flags=Counter()
for oi,(idx,i,a,C,D,cnt,M,f,inv) in enumerate(O):
 r=C[0]
 PC=profile(C,r);ac=rootkey(PC,r)
 for oj,s,PE in roots[(inv,rhist(C,r),ac)]:
  idx2,j,b,E,F,ct,N,g,_=O[oj]
  target=set(E)
  opts=[]
  for k in range(5):
   choices=[]
   for h in range(5):
    if PC[k][r[k]]!=PE[h][s[h]]:continue
    left=[v for v in range(3) if v!=r[k]]
    right=[v for v in range(3) if v!=s[h]]
    for vs in (right,right[::-1]):
     if any(PC[k][x]!=PE[h][y] for x,y in zip(left,vs)):continue
     m=[None]*3;m[r[k]]=s[h]
     for x,y in zip(left,vs):m[x]=y
     choices.append((h,tuple(m)))
   opts.append(choices)
  order=sorted(range(5),key=lambda k:len(opts[k])); maps=[None]*5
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
   common=sum(apply(x) in F for x in D)
   hist[common]+=1
   if common==0:
    MM={maps[k][0]:maps[k][1][v] for k,v in M.items()}; shared=MM.keys()&N.keys()
    flag=(f,g,len(shared),sum(MM[k]==N[k] for k in shared));flags[flag]+=1
    edges[(idx,idx2,*flag)]+=1
  go(0,0)
print('TOTAL orientations',len(O),'alignments',sum(hist.values()),'compatible',hist[0])
for k,v in sorted(hist.items()):print('intersection',k,v)
for k,v in sorted(flags.items()):print('flag',*k,v)
for k,v in sorted(edges.items()):print('edge',*k,v)
