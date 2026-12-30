"""WLOG normalize a 5-word subset of a high triple cell containing a D3 pair.
Astra crossing guarantees a high cell. A length4 code of size>=5 has D3
pair because d>=4 would allow at most3 words. Preserve the nominated
exceptional coordinate6, existing root and two possible pair anchors.
Exact enumerate all 5-word tail clique reps under stabilizer.
"""
import itertools,json,sys
from cnf_counter import CNF
P=tuple(itertools.product(range(3),repeat=4));W=list(itertools.product(range(3),repeat=7));X={w:i+1 for i,w in enumerate(W)}
hd=lambda x,y:sum(a!=b for a,b in zip(x,y))
branches=[((3,4,5),(1,1,1,0,0,0,0)),((3,4,6),(1,1,1,0,0,0,0)),((2,3,4),(1,1,0,0,0,0,1))]
d=json.load(open(sys.argv[1]));C=CNF(d['nv']);sels=[];archive=[]
for T,a in branches:
 free=tuple(i for i in range(7) if i not in T);z=(0,)*4;b=tuple(a[i] for i in free);assert hd(z,b)==3
 good=[w for w in P if hd(w,z)>=3 and hd(w,b)>=3];raw=0;reps=set()
 # Stabilizer of z and b, including position6 even when a free axis.
 perms=[p for p in itertools.permutations(range(4)) if tuple(b[j] for j in p)==b and (6 not in free or p[free.index(6)]==free.index(6))]
 flips=list(itertools.product(*[(0,1) if b[i]==0 else (0,) for i in range(4)]))
 def canon(A):
  out=[]
  for p in perms:
   for f in flips:
    out.append(tuple(sorted(tuple((-w[p[i]])%3 if f[i] else w[p[i]] for i in range(4)) for w in A)))
  return min(out)
 for v in itertools.combinations(good,3):
  if any(hd(x,y)<3 for x,y in itertools.combinations(v,2)):continue
  raw+=1;reps.add(canon((z,b,*v)))
 print('branch',T,'free',free,'anchor',b,'compatible tails',len(good),'5-cliques',raw,'stabilizer reps',len(reps),'maps',len(perms)*len(flips),flush=True)
 for A in sorted(reps):
  words=[]
  for w in A:
   x=[0]*7
   for i,v in zip(free,w):x[i]=v
   words.append(tuple(x))
  assert (0,)*7 in words and a in words
  sel=C.var();sels.append(sel)
  for w in words:C.add(-sel,X[w])
  archive.append((T,a,words))
C.add(*sels);C.dump(sys.argv[2]);print('total anchor reps',len(sels),'new vars',C.n-d['nv'],'new clauses',len(C.C),flush=True)
json.dump(dict(nv=C.n,nc=len(C.C),reps=archive),open(sys.argv[2]+'.meta','w'))
