"""Try actual 100-code in promising seven-syndrome support, using globally
applicable attributed Lyons bounds and exact Hamming/SAT constraints."""
from itertools import product,combinations
from pathlib import Path
import json,time,subprocess,sys,numpy as np
from cnf_counter import CNF
from binary_count import binsum,exact,le,ge,xor2,and2
from lyons_global_cuts import apply
from coset_five_normalization import P
J=json.load(open('/tmp/a373-all-seven-syndrome-supports.json'))
F=list(product(range(3),repeat=7));W=np.array(F)
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
def build(h,m,mode):
 r=next(x for x in J[h]['supports'] if x['mask']==m);T=set(map(tuple,r['T']));H=np.array([P[i] for i in J[h]['cols']]).T;S=W@H.T%3
 V=[w for w,z in zip(F,S) if tuple(z) in T];assert len(V)==567
 C=CNF(0);X={w:C.var() for w in V};exact(C,binsum(C,list(X.values())),100)
 # all seven syndrome classes must occur by independently proved global min7.
 for a in T:C.add(*[X[w] for w in V if tuple(np.array(w)@H.T%3)==a])
 C.add(X[V[0]])
 for a,b in combinations(V,2):
  if hd(a,b)<3:C.add(-X[a],-X[b])
 apply(C,X,pair=mode!='margin')
 # same kernel symmetry as prior, enough to orient near-solution search.
 L=[tuple(map(int,w)) for w in W[np.all(S==0,axis=1)] if any(w)];bas=[];span={(0,)*7}
 for w in L:
  if w in span:continue
  bas.append(w);span={tuple((a+k*b)%3 for a,b in zip(x,w)) for x in span for k in range(3)}
  if len(span)==81:break
 assert len(bas)==4
 for z in [tuple(k*x%3 for x in w) for w in bas for k in (1,2)]:
  p=C.true
  for w in V:
   a=X[w];b=X[tuple((x+y)%3 for x,y in zip(w,z))]
   if a==b:continue
   C.add(-p,a,-b);p=and2(C,p,-xor2(C,a,b))
 f=Path(f'/tmp/a373-seven-direct-lyons-{h}-{m}-{mode}.cnf');C.dump(f);print(h,m,mode,'vars',C.n,'clauses',len(C.C),flush=True);return f,C,X,V
if __name__=='__main__':
 h,m,mode,lim,cad=sys.argv[1:];h=int(h);m=int(m);lim=int(lim);f,C,X,V=build(h,m,mode);o=f.with_suffix('.out');p=f.with_suffix('.drat');t=time.monotonic()
 with o.open('w') as z:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(p)],stdout=z).returncode
 print('rc',rc,'seconds',time.monotonic()-t,flush=True)
 if rc==10:
  S={int(v) for l in o.read_text().splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0};A=[w for w in V if X[w] in S];assert len(A)==100 and all(hd(a,b)>=3 for a,b in combinations(A,2));Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n');print('ANSWER VERIFIED',flush=True)
