"""Exact first suffix-weight-1 shell representatives under triple-anchor symmetry."""
import itertools,collections,json
perms=list(itertools.permutations(range(3)));ix={p:i for i,p in enumerate(perms)}
par=[sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))%2 for p in perms]
G=sorted(set(tuple(ix[tuple(s[p[j]] for j in c)] for p in perms) for c in perms for s in perms));assert len(G)==36
def canon(B):return tuple(sorted(tuple(sorted(a)) for a in B))
def trans(B,g):return canon(tuple(tuple(sum(1<<g[i] for i in range(6) if z>>i&1) for z in a) for a in B))
def gen(i,B):
 if i==6:
  yield canon(B);return
 yield from gen(i+1,B)
 for k,(x,y) in enumerate(B):
  for s,z in enumerate((x,y)):
   if z and any(par[j]!=par[i] for j in range(6) if z>>j&1):continue
   a=list(B);p=[x,y];p[s]|=1<<i;a[k]=tuple(p);yield from gen(i+1,a)
 if len(B)<4:yield from gen(i+1,B+[(1<<i,0)])
def fixed(B):
 W=[(p,p,p,0,0,0,0) for p in range(3)]
 for j,(x,y) in enumerate(B):
  for s,z in enumerate((x,y)):
   for i in range(6):
    if z>>i&1:
     w=list(perms[i])+[0]*4;w[3+j]=s+1;W.append(tuple(w))
 return W
if __name__=='__main__':
 raw=set(gen(0,[]));reps=sorted({min(trans(B,g) for g in G) for B in raw});assert len(raw)==1341 and len(reps)==99
 h=lambda B:sum((x|y).bit_count() for x,y in B)
 assert [sum(h(B)==k for B in reps) for k in range(7)]==[1,1,5,10,22,27,33]
 hist=collections.Counter()
 for k in range(7):
  for S in itertools.combinations(range(6),k):
   for a in itertools.product(range(8),repeat=k):
    if all(a[i]!=a[j] or par[S[i]]==par[S[j]] for i in range(k) for j in range(i)):hist[k]+=1
 chk=collections.Counter()
 for B in raw:
  mul=1
  for i in range(len(B)):mul*=2*(4-i)
  chk[h(B)]+=mul
 assert chk==hist and sum(hist.values())==217225
 F=list(itertools.product(range(3),repeat=7));H=collections.defaultdict(list);R=[]
 for B in reps:
  W=fixed(B)
  assert all(sum(a!=b for a,b in zip(u,v))>=3 for u,v in itertools.combinations(W,2))
  U=[w for w in F if w in W or (sum(x!=0 for x in w[3:])>=2 and all(sum(a!=b for a,b in zip(u,w))>=3 for u in W))]
  H[len(W)-3].append(len(U));R.append(dict(shell=B,fixed=W,eligible=len(U)))
 print('labeled',sum(hist.values()),'suffix quotient',len(raw),'full quotient',len(reps),'hist',sorted(hist.items()))
 print('eligible ranges',[(k,min(v),max(v)) for k,v in sorted(H.items())])
 json.dump(R,open('/tmp/a373-triple-shell-classes.json','w'),indent=2)
