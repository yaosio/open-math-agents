"""Exact local distance3 shell feasibility, no-triple branch. For each 8-anchor class
split marked coordinate maximum m=7 and m>=8, with 15 or more neighbors.
No claim beyond this local shell condition; full candidate search remains open.
"""
from itertools import product,combinations
from pathlib import Path
from cnf_counter import CNF
from no_triple_lines import lines
from binary_count import binsum,ge,le
import subprocess,json,time,sys
F=list(product(range(3),repeat=7));V=[w for w in F if sum(v!=0 for v in w)==3];assert len(V)==280
def build(mode):
 C=CNF(0);X={w:C.var() for w in V};Y=[X[w] for w in V]
 bits=binsum(C,Y);ge(C,bits,16)
 for a,b in combinations(V,2):
  if sum(x!=y for x,y in zip(a,b))<3:C.add(-X[a],-X[b])
  # no full triple with zero center
  if all((x==0)==(y==0) for x,y in zip(a,b)):C.add(-X[a],-X[b])
 for a,b,c in lines():
  if all(F[i] in X for i in (a,b,c)):C.add(*[-X[F[i]] for i in (a,b,c)])
 for j in range(7):
  q=[X[w] for w in V if w[j]]
  if mode=='7':le(C,binsum(C,q),7)
  if j==0:ge(C,binsum(C,q),7 if mode=='7' else 8)
 f=Path(f'/tmp/a373-anchor-shell16-{mode}.cnf');C.dump(f);return C,X,f
if __name__=='__main__':
 mode=sys.argv[1];cad,trim=sys.argv[2:4];C,X,f=build(mode);J=json.load(open('/tmp/a373-eight-anchor-1.json'))['classes'];print(mode,C.n,len(C.C),'classes',len(J),flush=True)
 dummy=Path('/tmp/a373-projection2-dummy.cnf');sl=Path(f'/tmp/a373-anchor-shell16-{mode}.slots');sl.write_text(' '.join(map(str,X.values()))+'\n')
 p=subprocess.Popen(['/tmp/a373-incremental-phase',str(dummy),str(f),str(sl)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
 results=[];t0=time.monotonic()
 for i,W in enumerate(J):
  A=[X[tuple(w)] for w in W if any(w)];assert len(A)==7
  p.stdin.write('S 1 '+str(len(A))+' '+' '.join(map(str,A))+'\n');p.stdin.flush();rc,*sol=map(int,p.stdout.readline().split())
  if rc==20:
   assert sol and set(sol)<=set(A)
  results.append(dict(i=i,rc=rc,core=sol if rc==20 else []))
  if i%250==249:print(i+1,{r:sum(x['rc']==r for x in results) for r in (0,10,20)},'seconds',time.monotonic()-t0,flush=True)
 p.stdin.write('Q\n');p.stdin.flush();p.wait();json.dump(results,open(f'/tmp/a373-anchor-shell16-{mode}-results.json','w'));print('total',len(results),{r:sum(x['rc']==r for x in results) for r in (0,10,20)},time.monotonic()-t0,flush=True)
