"""Exhaustive Hamming-isometry classes of four mutually distance-3 ternary words.
Column equality partitions are the complete invariants under independent alphabet
permutations. Sort columns, and minimize across all permutations of the four rows.
"""
import itertools,collections,json
def norm(xs):
 d={}
 return tuple(d.setdefault(x,len(d)) for x in xs)
pairs=list(itertools.combinations(range(4),2))
parts=sorted({norm(p) for p in itertools.product(range(3),repeat=4)})
vec=[tuple(int(p[a]!=p[b]) for a,b in pairs) for p in parts]
counts=[]
def rec(i,left,sums,chosen):
 if i==len(parts):
  if left==0 and sums==[3]*6:counts.append(chosen[:])
  return
 for m in range(left+1):
  nxt=[a+m*b for a,b in zip(sums,vec[i])]
  if max(nxt)>3:break
  if any(v+left-m<3 for v in nxt):continue
  rec(i+1,left-m,nxt,chosen+[m])
rec(0,7,[0]*6,[])
def key(cols):
 return min(tuple(sorted(norm([c[i] for i in perm]) for c in cols)) for perm in itertools.permutations(range(4)))
types={}
for c in counts:
 cols=[p for p,m in zip(parts,c) for _ in range(m)]
 a=key(cols);types[a]=[''.join(str(c[i]) for c in a) for i in range(4)]
print('ordered-column-multiset patterns',len(counts),'isometry classes',len(types))
for i,words in enumerate(types.values()):
 print(i,words)
 assert all(sum(a!=b for a,b in zip(x,y))==3 for x,y in itertools.combinations(words,2))
json.dump(list(types.values()),open('distance3-K4-types.json','w'),indent=2)
