"""Constructive 100-code search by exact bipartite matching of 99-code unions.
Two valid parent codes have conflicts only between their two disjoint
differences. A Hall deficiency gives a larger code by Konig's theorem.
A perfect matching gives a DAG of implication SCCs describing all max
independent sets of the union, so generate exact mixed 99-codes cheaply.
Exploratory pool limits are not global impossibility claims."""
from itertools import product,combinations
from pathlib import Path
from collections import deque,Counter
import numpy as np,glob,json,random,time,sys
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching,connected_components
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8);ix={tuple(w):i for i,w in enumerate(F)}
D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2).astype(np.uint8);bad=D<3
rng=random.Random(20261229)
def validate(A,n=99):
 assert len(A)==n and len(set(A))==n and np.all(D[np.ix_(A,A)]+100*np.eye(n)>=3)
def save(A):
 A=sorted(A)[:100];validate(A,100)
 Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,F[i])) for i in A)+'\n');print('ANSWER VERIFIED',flush=True);sys.exit(0)
def recombine(A,B,children=True):
 common=A&B;L=sorted(A-common);R=sorted(B-common);n=len(L);assert n==len(R)
 if not n:return [],0,0
 G=bad[np.ix_(L,R)];match=maximum_bipartite_matching(csr_matrix(G),perm_type='column') # L to R
 assert len(match)==n;sz=np.count_nonzero(match>=0)
 if sz<n:
  inverse={v:i for i,v in enumerate(match) if v>=0};seenL={i for i,v in enumerate(match) if v<0};seenR=set();q=deque(seenL)
  while q:
   i=q.popleft()
   for j in np.flatnonzero(G[i]):
    j=int(j)
    if match[i]==j or j in seenR:continue
    seenR.add(j)
    if j in inverse and inverse[j] not in seenL:seenL.add(inverse[j]);q.append(inverse[j])
  Q=common|{L[i] for i in seenL}|{R[j] for j in range(n) if j not in seenR};assert len(Q)==99+n-sz;save(Q)
 if not children:return [],1,n
 # Perfect matching: matched pair i consists of L[i] and R[match[i]].
 # Choose L_i implies L_j for every edge L_i--R[match[j]].
 G=G[:,match];nc,lab=connected_components(csr_matrix(G),directed=True,connection='strong')
 if nc<=1:return [],nc,n
 edges=[set() for _ in range(nc)]
 for i,j in zip(*np.nonzero(G)):
  a,b=int(lab[i]),int(lab[j])
  if a!=b:edges[a].add(b)
 down=[]
 for c in range(nc):
  z={c};st=[c]
  while st:
   a=st.pop()
   for b in edges[a]:
    if b not in z:z.add(b);st.append(b)
  down.append(z)
 out=set()
 # Random closed unions and single SCC closures. Prefer truly mixed children.
 for _ in range(min(10,nc*2)):
  z=set();order=list(range(nc));rng.shuffle(order)
  for c in order[:rng.randint(1,max(1,nc//2))]:z|=down[c]
  if len(z)==nc or not z:continue
  Q=frozenset(common|{L[i] for i in range(n) if lab[i] in z}|{R[match[i]] for i in range(n) if lab[i] not in z})
  if Q not in (A,B):validate(sorted(Q));out.add(Q)
 return list(out),nc,n
def initial():
 P=set()
 for seed in (1,2,3):
  A=frozenset(ix[tuple(map(int,w))] for w in Path(f'/tmp/a373-fiber-seed-orbseed-{seed}.txt').read_text().split());validate(sorted(A));P.add(A)
 for f in glob.glob('/tmp/a373-hole-tabu-*-near-*.txt'):
  A=[ix[tuple(map(int,w))] for w in Path(f).read_text().split()];G=bad[np.ix_(A,A)];q=np.argwhere(np.triu(G,1))
  if len(q)!=1:continue
  for i in q[0]:
   B=frozenset(v for j,v in enumerate(A) if i!=j);validate(sorted(B));P.add(B)
 return sorted(P,key=lambda a:tuple(sorted(a)))
if __name__=='__main__':
 cap=int(sys.argv[1]);P=initial();seen=set(P);original=len(P);pairs=0;hist=Counter();start=time.monotonic();i=0
 print('initial exact99 parents',original,flush=True)
 while i<len(P) and i<cap:
  A=P[i];others=list(range(i));rng.shuffle(others)
  if i>=original:others=others[:min(len(others),80)]
  for j in others:
   B=P[j];Q,nc,n=recombine(A,B);pairs+=1;hist[nc]+=1
   for q in Q:
    if q not in seen and len(P)<cap:
     seen.add(q);P.append(q)
  if i%20==0:print('processed',i,'pool',len(P),'pair unions',pairs,'max SCC',max(hist,default=0),'elapsed',time.monotonic()-start,flush=True)
  i+=1
 print('complete pilot',i,'parents',len(P),'pair unions',pairs,'SCC histogram',dict(hist),'elapsed',time.monotonic()-start,flush=True)
 json.dump([sorted(q) for q in P],open('/tmp/a373-recombined-99-codes.json','w'))
