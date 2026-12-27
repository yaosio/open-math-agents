from itertools import combinations
from collections import Counter
def enum(m,base):
 allowed=sorted({a^b^t for i,a in enumerate(base)for b in base[:i]for t in (0,1)})
 missing=31-(26-m) # support = 1 + (25-m)
 print('m',m,'base',base,'allowed',len(allowed),'missing',missing)
 H=set(sum(1<<x for x in M)for M in combinations(allowed,missing))
 print('raw',len(H))
 # first full-rank m=5 simplex: exact orbit under affine simplex permutations
 # and shears along the repeated fibre direction e0.
 gen=[]
 if m==5 and base==[0,2,4,8,16]:
  for j in range(1,4):
   gen.append([x^(((x>>j^x>>(j+1))&1)*((1<<j)|(1<<(j+1))))for x in range(32)])
  gen.append([x^(2 if ((x>>2).bit_count()&1)else 0)for x in range(32)])
 # shear along e0 preserves every normalized fibre point as an unordered pair.
 for j in range(1,5):gen.append([x^(x>>j&1)for x in range(32)])
 def transform(M,g):
  r=0
  while M:
   x=(M&-M).bit_length()-1;M&=M-1;r|=1<<g[x]
  return r
 R=[];orbitcnt=0
 for M in sorted(H):
  if M not in H:continue
  H.remove(M);Q=[M]
  for z in Q:
   for g in gen:
    w=transform(z,g)
    if w in H:H.remove(w);Q.append(w)
  orbitcnt+=len(Q)
  Y=[1]*m+[x for x in range(2,32)if not(M>>x&1)]
  assert len(Y)==25
  c=Counter(a^b for i,a in enumerate(Y)for b in Y[:i])
  if min(c[d]for d in range(1,32))>=8:R.append(Y)
 print('orbit mass',orbitcnt,'capacity surviving reps',len(R))
 return R
if __name__=='__main__':
 for tag,B in [('simplex',[0,2,4,8,16]),('rank3',[0,2,4,8,6])]:
  R=enum(5,B)
  with open('a50-invol5-fibre5-'+tag+'.in','w')as f:
   for Y in R: print(*Y,file=f)
