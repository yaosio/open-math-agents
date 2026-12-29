from itertools import product,permutations,combinations
P=list(permutations(range(3)));W=list(product(range(3),repeat=4));idx={v:i for i,v in enumerate(W)};rot=[idx[(w[1],w[2],w[0],w[3])] for w in W]
Ls=[sum(p,()) for p in product(P,repeat=3) if all(len({p[i][j] for i in range(3)})==3 for j in range(3))]
perf=[tuple(sorted(idx[(i//3,i%3,a[i],b[i])] for i in range(9))) for a,b in product(Ls,repeat=2) if len(set(zip(a,b)))==9]
inv=[C for C in perf if {rot[x] for x in C}==set(C)];S=set()
for C in inv:
 for T in combinations(C,7):
  if {rot[x] for x in T}==set(T):S.add(T)
G=[tuple(idx[(s[w[p[0]]],s[w[p[1]]],s[w[p[2]]],t[w[3]])] for w in W) for p,s,t in product(P,repeat=3)]
raw=len(S);reps=[]
while S:
 T=min(S);reps.append(T);orb={tuple(sorted(g[x] for x in T)) for g in G};assert orb<=S;S-=orb
# A >=7 invariant fiber must use two nonconstant moving orbits and 1..3 fixed words; trim to seven.
for C in inv:
 assert sum(rot[x]==x for x in C)==3
print('perfect',len(perf),'invariant',len(inv),'raw seven',raw,'representatives',len(reps),flush=True)
open('/tmp/a373-largeC.txt','w').write('\n'.join(' '.join(map(str,r)) for r in reps)+'\n')
