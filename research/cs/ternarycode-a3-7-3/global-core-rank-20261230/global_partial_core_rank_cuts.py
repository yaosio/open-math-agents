"""Certified residual-pool rank inequalities, strengthened from forbidden core.
Every code has at most 99-|S| words in P(S), without requiring S selected.
Score isometric images by maximum excess over the cap in supplied phases.
Encode a few tight images, not all thousands of costly cardinality cuts.
"""
import itertools as I, numpy as np,json,sys
from pathlib import Path
from cnf_counter import CNF
sys.setrecursionlimit(10000)
W=np.array(list(I.product(range(3),repeat=7)),np.int16);p=3**np.arange(6,-1,-1)
R=json.load(open(sys.argv[1]));X=json.load(open(sys.argv[2]))['X'];top=int(sys.argv[3]);n=int(sys.argv[4]);out=sys.argv[5]
Q=np.zeros((2187,len(sys.argv[6:])),np.int16)
for i,f in enumerate(sys.argv[6:]):
 q=list(map(int,Path(f).read_text().split()));assert len(set(q))==len(q)==100;Q[q,i]=1
candidates=[];seen=set()
for j,r in enumerate(R):
 assert r['verified'] and r['status']==20
 S=r['words'];V=np.flatnonzero(np.all(np.count_nonzero(W[:,None]!=W[S],axis=2)>=3,axis=1));cap=99-len(S);assert len(V)==r['pool']
 best=-100;hist={}
 for k in range(7):
  A=W[V][:,[(i+k)%7 for i in range(7)]]
  T=(((W[:,None,:]+A[None,:,:])%3)@p).astype(np.int16)
  score=Q[T].sum(axis=1)
  M=score.max(axis=1)-cap
  for t,m in enumerate(M):
   m=int(m);hist[m]=hist.get(m,0)+1;best=max(best,m)
   if m>=-2:
    mask=tuple(sorted(map(int,T[t])));key=(mask,cap)
    if key not in seen:candidates.append((m,j,k,t,mask,cap,score[t].tolist()));seen.add(key)
 print('core',j,'cap',cap,'pool',len(V),'max excess',best,'hist',sorted(hist.items()),flush=True)
C=CNF(top);rows=[]
for m,j,k,t,V,cap,s in sorted(candidates,reverse=True)[:n]:
 print('selected',m,j,k,t,s,flush=True)
 C.atmost([X[v] for v in V],cap);rows.append(dict(core=j,rotation=k,translation=t,cap=cap,pool=V,phase_counts=s))
C.dump(out);Path(out+'.json').write_text(json.dumps(rows));print('selected masks',len(rows),'vars',C.n-top,'clauses',len(C.C))
