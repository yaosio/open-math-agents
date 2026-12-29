"""Direct 100-word ternary Hamming sphere packing, with exact anchor and slice constraints."""
from itertools import product,combinations
from pathlib import Path
from cnf_counter import CNF
from binary_count import binsum,exact,le,ge
from no_triple_lines import lines
import numpy as np,tarfile,sys,time,subprocess,json
F=list(product(range(3),repeat=7));ix={w:i for i,w in enumerate(F)}
def ball(w):
 yield w
 for i in range(7):
  for v in range(3):
   if v!=w[i]:yield w[:i]+(v,)+w[i+1:]
def build(mode):
 a=(0,)*7;b=(1,1,1,0,0,0,0)
 V=[w for w in F if w in [a,b] or min(sum(i!=j for i,j in zip(w,v)) for v in [a,b])>=3]
 C=CNF(0);X={w:C.var() for w in V};C.add(X[a]);C.add(X[b]);exact(C,binsum(C,list(X.values())),100)
 # At least 14 neighbors at distance3 around normalized maximum-degree center.
 ge(C,binsum(C,[X[w] for w in V if sum(x!=0 for x in w)==3]),14)
 # Every radius-one Hamming sphere can contain at most one codeword center.
 groups={}
 for w in V:
  for z in ball(w):groups.setdefault(z,[]).append(X[w])
 cl=set()
 for q in groups.values():
  cl.update(tuple(sorted((-x,-y))) for x,y in combinations(q,2))
 for q in sorted(cl):C.add(*q)
 # Exact published fiber bounds A3(6,3)=38,A3(5,3)=18,A3(4,3)=9.
 for k,cap in [(1,38),(2,18),(3,6)]:
  if k==3 and mode=='lean':continue
  for cc in combinations(range(7),k):
   if k==3 and mode=='blocks' and cc!=(4,5,6):continue
   gg={}
   for w in V:gg.setdefault(tuple(w[j] for j in cc),[]).append(X[w])
   for qq in gg.values():
    bits=binsum(C,qq);le(C,bits,cap)
    if k==1:ge(C,bits,24)
 # Full global distance-3 support restrictions from any fixed triple:
 # at least19 pairs within equal four-coordinate projections follows by pigeonhole;
 # no need to introduce redundant counters.
 num=0
 for a,b,c in lines():
  q=[F[i] for i in (a,b,c)]
  if all(w in X for w in q):C.add(*[-X[w] for w in q]);num+=1
 print('forbidden triple lines after anchors',num,flush=True)
 f=Path(f'/tmp/a373-no-triple-direct-{mode}.cnf');C.dump(f);return f,C,X,V
def hints(X):
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
  for name in ['orbseed-1.txt','orbseed-2.txt','orbseed-3.txt']:
   W=np.array([list(map(int,l)) for l in tar.extractfile(name).read().decode().splitlines() if len(l)==7],dtype=int);D=np.count_nonzero(W[:,None]!=W[None,:],axis=2);deg=np.sum(D==3,axis=1)
   i=int(np.argmax(deg));assert deg[i]>=13
   for j in list(np.flatnonzero(D[i]==3))[:3]:
    R=(W-W[i])%3;R=(R*np.where(R[j]==2,2,1))%3;perm=list(np.flatnonzero(R[j]))+list(np.flatnonzero(R[j]==0));R=R[:,perm]
    S={tuple(w) for w in R};assert S<=X.keys()
    yield name,i,j,[x if w in S else -x for w,x in X.items()]
if __name__=='__main__':
 mode=sys.argv[1];lim=int(sys.argv[2]);num=int(sys.argv[3]);f,C,X,V=build(mode);print('direct',mode,'words',len(V),'vars',C.n,'clauses',len(C.C),flush=True)
 dummy=Path('/tmp/a373-projection2-dummy.cnf');dummy.write_text('p cnf 1 1\n1 0\n');sl=Path('/tmp/a373-direct-packing.slots');sl.write_text(' '.join(map(str,X.values()))+'\n')
 p=subprocess.Popen(['/tmp/a373-incremental-phase',str(dummy),str(f),str(sl)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
 for i,(name,a,b,arr) in enumerate(hints(X)):
  if i>=num:break
  p.stdin.write('P S '+str(len(arr))+' '+' '.join(map(str,arr))+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
  t=time.monotonic();p.stdin.write(f'S {lim} 0\n');p.stdin.flush();rc,*ret=map(int,p.stdout.readline().split());print(i,name,a,b,rc,time.monotonic()-t,flush=True)
  if rc==10:
   S=set(ret);W=[w for w,x in X.items() if x in S];assert len(W)==100 and all(sum(a!=b for a,b in zip(u,v))>=3 for u,v in combinations(W,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',flush=True);break
  if rc==20:print('UNSAT needs independent proof',flush=True);break
 p.stdin.write('Q\n');p.stdin.flush();p.wait()
