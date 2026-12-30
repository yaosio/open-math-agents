"""Cover a missing five-word anchor orbit: search all given near sets,
all high triple fibers and all valid 5-subsets. Exact Hamming isometry
test via equality partitions of each coordinate under row bijections.
If matching target rep, extend to seven coordinate isometry, normalize.
"""
import itertools as I,json,sys,collections
from pathlib import Path
W=list(I.product(range(3),repeat=7));ix={w:i for i,w in enumerate(W)};R=json.load(open(sys.argv[1]))['reps'];target=R[int(sys.argv[4])];T=[W[i][3:] for i in target]
def d(a,b):return sum(x!=y for x,y in zip(a,b))
def col(v):
 D={};return tuple(D.setdefault(x,len(D)) for x in v)
def sig(A):return [col([v[j] for v in A]) for j in range(4)]
def coarse(A):return sorted(sorted(collections.Counter(v[j] for v in A).values()) for j in range(4)),sorted(d(a,b) for a,b in I.combinations(A,2))
goal=sorted(sig(T));gc=coarse(T);perm=list(I.permutations(range(5)))
def align(A):
 if coarse(A)!=gc:return None
 for p in perm:
  Z=[A[i] for i in p]
  # Equality matrix necessary before comparing column partitions.
  if any(d(Z[i],Z[j])!=d(T[i],T[j]) for i,j in I.combinations(range(5),2)):continue
  a=sig(Z)
  if sorted(a)!=goal:continue
  used=set();axes=[];maps=[]
  for k,s in enumerate(sig(T)):
   j=next(j for j,t in enumerate(a) if t==s and j not in used);used.add(j);axes.append(j)
   m={Z[i][j]:T[i][k] for i in range(5)}
   for x,y in zip(sorted(set(range(3))-set(m)),sorted(set(range(3))-set(m.values()))):m[x]=y
   maps.append(m)
  return axes,maps
 return None
vals=list(map(int,Path(sys.argv[2]).read_text().split()));n=vals[0];assert len(vals)==1+100*n;matches=[]
for h in range(n):
 S=vals[1+100*h:1+100*(h+1)];A=[W[x] for x in S];found=False
 for fixed in I.combinations(range(7),3):
  free=[i for i in range(7) if i not in fixed];G=collections.defaultdict(list)
  for w in A:G[tuple(w[i] for i in fixed)].append(tuple(w[i] for i in free))
  for key,V in G.items():
   if len(V)<5:continue
   for C in I.combinations(V,5):
    if not all(d(a,b)>=3 for a,b in I.combinations(C,2)):continue
    q=align(C)
    if q is None:continue
    axes,maps=q;Q=[]
    for w in A:
     z=tuple((w[i]-a)%3 for i,a in zip(fixed,key))+tuple(maps[k][w[free[j]]] for k,j in enumerate(axes));Q.append(ix[z])
    assert set(target)<=set(Q) and len(set(Q))==100
    matches.append(dict(source=h,words=Q));found=True;break
   if found:break
  if found:break
 print(h,'match',found,flush=True)
Path(sys.argv[3]).write_text(json.dumps(matches));print('END',len(matches),'matches from',n,flush=True)
