"""Direct mixed triangular-bipyramid parity cuts around nominated roots.
Six support triples with two apices and base triangle; each used pair
occurs twice, and every shared pair's two incident fibers cannot have
same equality signs if at least one has 3 words. XOR per triple is 1;
9 shared pairs require opposite parity, impossible for 6 triples.
Allow two potentially size2 faces iff nonadjacent in dual prism; six
maximal independent pairs. All other four fibers must be size>=3.
Guard by selected root. Every code containing any such rooted pattern
is invalid. We apply only the union of normalized branch anchor words
to limit clauses; not an exhaustive global check.
"""
import itertools as I,json,sys
W=list(I.product(range(3),repeat=7));ix={w:i+1 for i,w in enumerate(W)}
M=json.load(open(sys.argv[1]));O={(tuple(T),tuple(q)):u for T,q,u in M['occ']}
A=json.load(open(sys.argv[2]))['reps'];roots=sorted({tuple(w) for r in A for w in r[-1]})
patterns=[]
for S in I.combinations(range(7),5):
 for ap in I.combinations(S,2):
  base=[j for j in S if j not in ap];F=[tuple(sorted((a,*b))) for a in ap for b in I.combinations(base,2)]
  edge=[(i,j) for i,j in I.combinations(range(6),2) if len(set(F[i])&set(F[j]))==2]
  assert len(edge)==9
  independent=[(i,j) for i,j in I.combinations(range(6),2) if (i,j) not in edge]
  assert len(independent)==6
  patterns.append((F,independent))
assert len(patterns)==210
clauses=[]
for x in roots:
 for F,Q in patterns:
  U=[]
  for S in F:
   T=tuple(j for j in range(7) if j not in S);q=tuple(x[j] for j in T);U.append(O[T,q])
  for i,j in Q:clauses.append([-ix[x]]+[-u[1 if k in (i,j) else 2] for k,u in enumerate(U)])
# Independently enumerate all 4 valid parity triples per face on prototype.
F,Q=patterns[0];E=[(i,j,tuple(sorted(set(F[i])&set(F[j])))) for i,j in I.combinations(range(6),2) if len(set(F[i])&set(F[j]))==2]
maps=[list(I.combinations(f,2)) for f in F];patterns3=[x for x in I.product(range(2),repeat=3) if sum(x)%2==1]
assert not any(all(v[i][maps[i].index(p)]!=v[j][maps[j].index(p)] for i,j,p in E) for v in I.product(patterns3,repeat=6))
with open(sys.argv[4],'w') as f:
 print('p cnf',int(sys.argv[3]),len(clauses),file=f)
 for c in clauses:print(*c,0,file=f)
print('anchor roots',len(roots),'bipyramid shapes',len(patterns),'clauses',len(clauses),'parity contradiction independently exhausted')
