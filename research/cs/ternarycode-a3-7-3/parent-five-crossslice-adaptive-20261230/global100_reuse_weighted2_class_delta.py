"""Transfer highest-frequency actual literal images of independently verified
canonical 4D slice classes into every exact 5-projection. Match membership
file records from audited isometry quotient; no parent restriction in cut.
"""
import sys,json,itertools as I,collections as C
from cnf_counter import CNF
m=json.load(open(sys.argv[1]));d=json.load(open(sys.argv[2]));Z=CNF(d['nv'])
O={(tuple(T),tuple(y)):u for T,y,u in m['occ']};S=list(I.combinations(range(7),5));F=list(I.product(range(3),repeat=5));W=list(I.product(range(3),repeat=7))
q=json.load(open('/tmp/a373-parent-five-slice-weighted-results.json'));old=json.load(open('/tmp/a373-parent-five-slice-weighted-results-1000.json'));prior={x['id'] for x in old if x['verified']};bad={x['id']:x for x in q if x['verified'] and x['status']==20 and x['id'] not in prior}
p=json.load(open('/tmp/a373-parent-five-extensions.json'));P=p['parents'];T=p['projections'];H=C.Counter();proof={}
old=None;B=None
for line in open('/tmp/a373-parent-five-slice-orbit-membership.txt'):
 a,b,x,*ids=map(int,line.split())
 if any(i in prior for i in ids) or not any(i in bad for i in ids):continue
 if old!=(a,b):
  old=(a,b);V=[tuple(W[w][j] for j in T[b]) for w in P[a]];B={(j,s):tuple(sum(v[k]*3**(4-k) for k in range(5)) for v in V if v[j]==s) for j in range(5) for s in range(3)}
 for j,i in enumerate(ids):
  if i not in bad:continue
  z=tuple(sorted(B[j,F[x][j]]+(x,)));assert len(z)==len(bad[i]['P']) and len(set(z))==len(z)
  H[z]+=1;proof[z]=i
print('all distinct literal masks from verified classes',len(H),'max occurrence',max(H.values()),flush=True)
# Avoid dumping too many long clauses; choose most frequently recurring
# exact literal masks, not a claim of covering every other image.
limit=int(sys.argv[4]);A=[q for q,n in H.most_common(limit)]
for T in S:
 U=[O[T,y][0] for y in F]
 for q in A:Z.add(*[-U[i] for i in q])
Z.dump(sys.argv[3]);json.dump(dict(nv=Z.n,nc=len(Z.C)),open(sys.argv[3]+'.meta','w'))
json.dump([dict(mask=q,class_id=proof[q],frequency=H[q]) for q in A],open(sys.argv[3]+'.masks.json','w'))
print('selected',len(A),'clauses',len(Z.C)-1,flush=True)
