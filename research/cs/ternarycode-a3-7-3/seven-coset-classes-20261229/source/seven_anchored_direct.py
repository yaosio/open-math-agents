"""Direct constructive SAT with a complete normalized catalog of 12-word anchors.
Uses prior attributed Lyons marginal cuts. Negative results are conditional
on those bounds; positive witness verified directly in the unrestricted cube."""
from itertools import product,combinations
from pathlib import Path
import json,time,subprocess,sys,numpy as np
from cnf_counter import CNF
from binary_count import binsum,exact,le,ge
from lyons_global_cuts import apply
from coset_five_normalization import P
from seven_coset_direct_lyons import hd
J=json.load(open('/tmp/a373-all-seven-syndrome-supports.json'))
F=list(product(range(3),repeat=7));W=np.array(F)
def build(h,m,a,b,mode):
 r=next(x for x in J[h]['supports'] if x['mask']==m);T=set(map(tuple,r['T']));H=np.array([P[i] for i in J[h]['cols']]).T;S=W@H.T%3
 V=[w for w,z in zip(F,S) if tuple(z) in T];assert len(V)==567
 C=CNF(0);X={w:C.var() for w in V};exact(C,binsum(C,list(X.values())),100)
 for a0 in T:C.add(*[X[w] for w in V if tuple(np.array(w)@H.T%3)==a0])
 for u,v in combinations(V,2):
  if hd(u,v)<3:C.add(-X[u],-X[v])
 cells=[[w for w in V if w[a]==x and w[b]==y] for x,y in product(range(3),repeat=2)];assert all(len(c)==63 for c in cells)
 counts=[binsum(C,[X[w] for w in cell]) for cell in cells]
 exact(C,counts[0],12)
 for c in counts[1:]:le(C,c,12)
 keep=set()
 for l in Path('/tmp/a373-seven-paircell-survivors.txt').read_text().splitlines():
  _,hh,mm,aa,bb,mask,*_=l.split()
  if (int(hh),int(mm),int(aa),int(bb))==(h,m,a,b):keep.add(int(mask))
 sels=[]
 for l in Path('/tmp/a373-seven-ninecell-survivors.txt').read_text().splitlines():
  _,hh,mm,aa,bb,mask,*z=l.split();mask=int(mask)
  if (int(hh),int(mm),int(aa),int(bb))!=(h,m,a,b) or mask not in keep:continue
  sel=C.var();sels.append(sel);caps=list(map(int,z[:9]));Q=list(map(int,z[9:]))
  for i,w in enumerate(cells[0]):
   if mask>>i&1:C.add(-sel,X[w])
  for j in range(1,9):
   for i,w in enumerate(cells[j]):
    if not (Q[j-1]>>i&1):C.add(-sel,-X[w])
 C.add(*sels);assert sels
 apply(C,X,pair=mode=='full')
 f=Path(f'/tmp/a373-seven-anchored-{h}-{m}-{mode}.cnf');C.dump(f)
 print(h,m,a,b,mode,'anchor catalog',len(sels),'vars',C.n,'clauses',len(C.C),flush=True);return f,C,X,V
if __name__=='__main__':
 h,m,a,b,mode,lim,cad=sys.argv[1:];h,m,a,b,lim=map(int,(h,m,a,b,lim));f,C,X,V=build(h,m,a,b,mode);o=f.with_suffix('.out');p=f.with_suffix('.drat');t=time.monotonic()
 with o.open('w') as z:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(p)],stdout=z).returncode
 print('rc',rc,'seconds',time.monotonic()-t,flush=True)
 if rc==10:
  S={int(v) for l in o.read_text().splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0};A=[w for w in V if X[w] in S];assert len(A)==100 and all(hd(a,b)>=3 for a,b in combinations(A,2));Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n');print('ANSWER VERIFIED',flush=True)
