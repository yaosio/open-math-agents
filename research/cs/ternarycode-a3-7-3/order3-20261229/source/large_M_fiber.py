"""Exact classification of seven-word nonconstant second-triple fibers, up to centralizer/normalizer of double cycle. A larger fiber contains one of these."""
from itertools import product, permutations,combinations
P=list(permutations(range(3))); W=list(product(range(3),repeat=4)); index={v:i for i,v in enumerate(W)}
Ls=[sum(p,()) for p in product(P,repeat=3) if all(len({p[i][j] for i in range(3)})==3 for j in range(3))]
perfect=[]
for a,b in product(Ls, repeat=2):
 if len(set(zip(a,b)))!=9:continue
 C=tuple(sorted(index[(i//3,i%3,a[i],b[i])] for i in range(9)))
 perfect.append(C)
assert len(set(perfect))==len(perfect)
# full isometries preserving the first anchor 001 and normalizing simultaneous rotation:
# second coordinate permutations arbitrary (reflection coupled to swapping equal positions of first triple), common symbols, tail symbols.
G=[]
for p,s,t in product(P,repeat=3):
 G.append(tuple(index[(s[w[p[0]]],s[w[p[1]]],s[w[p[2]]],t[w[3]])] for w in W))
S=set()
for C in perfect:
 for T in combinations(C,7):
  if any(len(set(W[w][:3]))==1 for w in T):continue
  S.add(T)
raw=len(S);reps=[]
while S:
 t=min(S);reps.append(t);orb={tuple(sorted(g[x] for x in t)) for g in G};assert orb<=S;S-=orb
print('Latin squares',len(Ls),'perfect codes',len(perfect),'7-subsets allowed',raw,'representatives',len(reps),flush=True)
open('/tmp/a373-largeM.txt','w').write('\n'.join(' '.join(map(str,r)) for r in reps)+'\n')
