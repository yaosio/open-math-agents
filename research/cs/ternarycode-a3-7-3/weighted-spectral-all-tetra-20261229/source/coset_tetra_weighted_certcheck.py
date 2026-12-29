"""Replay only the integer certificates of weighted Fourier bounds without
optimization. Reconstruct all graph shifts and face/ball inequalities."""
from itertools import product,permutations,combinations
import numpy as np,json
from pathlib import Path
# Use exact normalization, rows, Eisenstein determinants and independent
# kernel decomposition already replayed by coset_tetra_verify.py.
s=Path(__file__).with_name('coset_tetra_weighted_spectral.py').read_text();s=s[:s.index('def run(s):')].replace('return C,Q,np.array(B,dtype=np.int64),weights','return C,Q,np.array(B,dtype=np.int64),weights,shifts');exec(s)
pairs=list(combinations(range(4),2));n=0;covered=set()
for name,suffix in [('weighted',''),('edge-weighted',''),('individual','-fast'),('individual','-lazy')]:
 p=Path(f'/tmp/a373-coset-tetra-{name}-spectral{suffix}.json')
 if not p.exists():continue
 for r in json.loads(p.read_text()):
  if not r.get('excluded'):continue
  s=tuple(r['s']);C,Q,B,w,shifts=blocks(s)
  ds=np.array(r.get('ds',r.get('diagonal')),dtype=np.int64);den=r['den']
  if name=='weighted':
   E=[(i,j,u) for i,j in pairs for u in shifts[i,j]];ww=np.full(len(E),den,dtype=np.int64)
  elif name=='edge-weighted':
   E=[(i,j,u) for i,j in pairs for u in shifts[i,j]]
   ww=np.array([r['weights'][pairs.index((i,j))] for i,j,u in E],dtype=np.int64)
  else:
   E=[(i,j,u) for i,j in pairs for u in shifts[i,j]]
   assert [(i,j,list(map(int,u))) for i,j,u in E]==[(i,j,u) for i,j,u in r['edges']]
   ww=np.array(r['weights'],dtype=np.int64)
  N=np.array([2*C[:,i]*C[:,j] for i,j,u in E]).T;R=C*(81-C)
  margin=int((N@ww-R@ds).min());assert margin==r['margin']>0
  minima=[10**50]*4
  for a in V4[1:]:
   M=[[(int(ds[i]) if i==j else 0,0) for j in range(4)] for i in range(4)]
   for k,(i,j,u) in enumerate(E):
    x,y=M[i][j];xx,yy=roots[int(a@u%3)];xx*=int(ww[k]);yy*=int(ww[k]);M[i][j]=x+xx,y+yy;M[j][i]=x+xx-y-yy,-y-yy
   for k in range(1,5):
    x,y=det([r[:k] for r in M[:k]]);assert not y and x>0;minima[k-1]=min(minima[k-1],x)
  assert minima==r['mins'];assert s not in covered;covered.add(s);n+=1;print(name,s,'strict margin',margin,'certified',flush=True)
assert covered==set(live);print('exact weighted certificates',n,'ALL',len(live),'live classes excluded; total',106)
