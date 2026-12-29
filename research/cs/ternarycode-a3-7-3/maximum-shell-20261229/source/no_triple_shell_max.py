"""Local shell maximum around one center without ANY full triple among shell words/center."""
from anchor_shell_screen import *
from binary_count import exact
from itertools import combinations
def buildmax(k):
 C=CNF(0);X={w:C.var() for w in V};exact(C,binsum(C,list(X.values())),k)
 for a,b in combinations(V,2):
  if sum(x!=y for x,y in zip(a,b))<3 or all((x==0)==(y==0) for x,y in zip(a,b)):C.add(-X[a],-X[b])
 for a,b,c in lines():
  if all(F[i] in X for i in (a,b,c)):C.add(*[-X[F[i]] for i in (a,b,c)])
 return C,X
if __name__=='__main__':
 cad,trim=sys.argv[1:3]
 for k in range(28,15,-1):
  C,X=buildmax(k);f=Path(f'/tmp/a373-no-triple-shell-max-{k}.cnf');C.dump(f);o=f.with_suffix('.out');p=f.with_suffix('.drat');v=f.with_suffix('.verify');t=time.monotonic()
  with o.open('w') as z:rc=subprocess.run([cad,'-q','-t','10',str(f),str(p)],stdout=z).returncode
  print(k,rc,time.monotonic()-t,flush=True)
  if rc==10:
   vals={int(x) for l in o.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0};W=[(0,)*7]+[w for w,x in X.items() if x in vals];assert len(W)==k+1 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(W,2))
   S=set(W);assert not any(all(F[i] in S for i in (a,b,c)) for a,b,c in lines());json.dump(W,open('/tmp/a373-no-triple-shell-max-witness.json','w'));break
  if rc==20:
   with v.open('w') as z:subprocess.run([trim,str(f),str(p)],stdout=z,stderr=subprocess.STDOUT)
   assert 's VERIFIED' in v.read_text()
