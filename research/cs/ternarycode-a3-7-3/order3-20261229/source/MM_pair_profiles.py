from itertools import product, permutations, combinations
P=list(permutations(range(3)));W=list(product(range(3),repeat=4));idx={v:i for i,v in enumerate(W)}
G=[tuple(idx[(s[w[p[0]]],s[w[p[1]]],s[w[p[2]]],t[w[3]])] for w in W) for p,s,t in product(P,repeat=3)]
rotate=lambda w:w[1:3]+w[:1]+w[4:6]+w[3:4]+w[6:]
def orbit(x):
 w=(0,0,1)+W[x];return (w,rotate(w),rotate(rotate(w)))
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
U=[i for i,w in enumerate(W) if len(set(w[:3]))==2];S={p for p in combinations(U,2) if min(D(a,b) for a in orbit(p[0]) for b in orbit(p[1]))>=3};raw=len(S);R=[]
while S:
 p=min(S);R.append(p);orb={tuple(sorted(g[x] for x in p)) for g in G};assert orb<=S;S-=orb
print('labeled M+M pairs',raw,'representatives',len(R),R)
open('/tmp/a373-MMpairs.txt','w').write('\n'.join(' '.join(map(str,r)) for r in R)+'\n')
