"""For each remaining syndrome family, seek a size34 code in each fixed
coordinate-zero slice. All fixed-value slices for that coordinate are affine
translates because the other six projective columns still span F3^3.
A single coordinate with exact slice upper33 excludes the whole family."""
from itertools import product,combinations
from pathlib import Path
import numpy as np,json,subprocess,time,sys
from cnf_counter import CNF
from binary_count import binsum,exact,le,ge
from coset_five_normalization import P,base
J=json.load(open('/tmp/a373-coset-five-normalization.json'));W=list(product(range(3),repeat=6))
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
def build(i,j):
 r=J[i];T0=base+[tuple(r['type'])];H=np.array([P[k] for k in r['s']]).T;T=np.delete(H,j,axis=1)
 assert len({tuple(np.array(w)@T.T%3) for w in W})==27
 G=[[w for w in W if tuple(np.array(w)@T.T%3)==v] for v in T0];assert [len(g) for g in G]==[27]*5
 V=sorted(set().union(*G));C=CNF(0);X={w:C.var() for w in V};exact(C,binsum(C,list(X.values())),34)
 # Any nonempty solution translates along kernel to hit one of five
 # fixed representatives. This OR does not fix which syndrome is used.
 C.add(*[X[min(g)] for g in G])
 for a,b in combinations(V,2):
  if hd(a,b)<3:C.add(-X[a],-X[b])
 # 6D projected subcodes of known max18 (5 trits),9 (4 trits).
 for k,cap in [(1,18),(2,9)]:
  for cc in combinations(range(6),k):
   groups={}
   for w in V:groups.setdefault(tuple(w[l] for l in cc),[]).append(X[w])
   for Q in groups.values():
    if len(Q)>cap:le(C,binsum(C,Q),cap)
    if k==1:ge(C,binsum(C,Q),max(0,34-2*cap))
 f=Path(f'/tmp/a373-coset-five-general-slice-{i}-{j}.cnf');C.dump(f);return f,C,X,V,T
if __name__=='__main__':
 cad,trim,lim=sys.argv[1:4];lim=int(lim);log=[];t=time.monotonic()
 weighted=json.load(open('/tmp/a373-coset-five-slice-weighted-results.json'));prior=json.load(open('/tmp/a373-coset-five-general-slice-results.json'))
 for i in [38,94,138,146,158,159,190,204]:
  poss={x['j'] for x in prior if x['i']==i and x['rc']==10}
  order=[x['j'] for x in sorted([x for x in weighted if x['i']==i and x['j'] not in poss],key=lambda x:-x['margin'])][:2]
  for j in order:
   f,C,X,V,T=build(i,j);pr=f.with_suffix('.drat');o=f.with_suffix('.out');st=time.monotonic()
   with o.open('w') as z:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(pr)],stdout=z).returncode
   ok=False
   if rc==20:
    R=subprocess.run([trim,str(f),str(pr)],capture_output=True,text=True);ok='s VERIFIED' in R.stdout;assert ok
   if rc==10:
    M={int(v) for l in o.read_text().splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0};S=[w for w in V if X[w] in M];assert len(S)==34 and all(hd(a,b)>=3 for a,b in combinations(S,2))
   p=dict(i=i,j=j,rc=rc,verified=ok,sec=time.monotonic()-st,words=[''.join(map(str,w)) for w in S] if rc==10 else None);log.append(p);print({k:v for k,v in p.items() if k!='words'},flush=True)
   json.dump(log,open('/tmp/a373-coset-five-general-slice-second-results.json','w'))
   if rc==20:break
 print('total secs',time.monotonic()-t,flush=True)
