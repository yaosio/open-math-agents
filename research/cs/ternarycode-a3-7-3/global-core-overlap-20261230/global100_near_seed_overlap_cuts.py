"""Transfer verified minimum repair exclusions into unconditional global cuts.
If actual100 code C retained >=100-r of a near100 seed S, then
deleting S minus C and inserting C minus S is a repair of radius <=r, impossible
by complete independently verified minimal-radius 1..r exclusions.
Thus sum of actual selected words in S <=99-r, equivalently at least
r+1 missing. Applies to every isometric image of S. Only use supplied
verified repair radii; normalization is an isometry, not a new claim.
Generate a small set of high-fiber-rooted images to avoid all-image
combinatorial explosion. Balanced capped totalizer encodes missing
count>=r+1, exact. No restriction on actual100 beyond proven cut.
"""
import sys,json,itertools as I,collections
from pathlib import Path
from cnf_counter import CNF
W=list(I.product(range(3),repeat=7));ix={w:i for i,w in enumerate(W)}
mode=sys.argv[1];start=int(sys.argv[2]);C=CNF(start);X=list(range(1,2188)) if mode=='full' else json.load(open(sys.argv[3]))['X']
spec=json.load(open(sys.argv[4]));out=sys.argv[5];images={}
def record(q,r,label):
 q=tuple(sorted(q));assert len(q)==len(set(q))==100
 if q not in images or images[q][0]<r:images[q]=(r,label)
def norm(S,a,b,T):
 A=W[a];B=W[b];same=[j for j in range(7) if A[j]==B[j]];diff=[j for j in range(7) if A[j]!=B[j]];assert len(same)==4 and len(diff)==3 and set(T)<=set(same)
 u=next(j for j in same if j not in T)
 axes=list(T)+([u]+diff if mode=='thin' else diff+[u])
 sign=[1 if A[j]==B[j] or (B[j]-A[j])%3==1 else 2 for j in range(7)]
 Z=[ix[tuple((W[x][j]-A[j])*sign[j]%3 for j in axes)] for x in S]
 assert 0 in Z and ix[(0,0,0,0,1,1,1) if mode=='thin' else (0,0,0,1,1,1,0)] in Z
 return Z
for item in spec:
 S=list(map(int,Path(item['path']).read_text().split()));r=item['radius'];name=item['name'];record(S,r,name+' original')
 if item.get('anchor'):
  Q=[]
  for x in S:
   w=list(W[x]);w[3],w[6]=w[6],w[3];Q.append(ix[tuple(w)])
  record(Q,r,name+' rotated')
 if int(item.get('images',3))<=0:continue
 A=[]
 for a in S:
  for b in S:
   if a==b:continue
   same=[j for j in range(7) if W[a][j]==W[b][j]]
   if len(same)!=4:continue
   for T in I.combinations(same,3):
    z=sum(all(W[x][j]==W[a][j] for j in T) for x in S)
    if z>=5:A.append((-z,a,b,T))
 A.sort();cnt=0
 for _,a,b,T in A:
  q=tuple(sorted(norm(S,a,b,T)))
  if q in images:continue
  record(q,r,name+' high-fiber-normalized');cnt+=1
  if cnt>=int(item.get('images',3)):break
for S,(r,label) in images.items():
 rows=[[-X[x]] for x in S];k=r+1
 while len(rows)>1:
  rows.sort(key=len);a,b=rows[:2];rows=rows[2:]+[C.merge_unary(a,b,k)]
 assert len(rows[0])==k;C.add(rows[0][-1])
C.dump(out);json.dump([dict(seed=q,r=r,source=s) for q,(r,s) in images.items()],open(out+'.masks.json','w'))
print('overlap cuts',len(images),'new vars',C.n-start,'new clauses',len(C.C),'top',C.n)
