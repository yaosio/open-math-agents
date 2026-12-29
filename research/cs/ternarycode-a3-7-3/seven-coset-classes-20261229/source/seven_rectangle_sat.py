"""Any 100-code forces at least one 2x2 rectangle with >=45 words.
For a fixed H and syndrome support, all nine symbol-pair choices of a
coordinate pair are isometric by a kernel translation. Thus if one pair's
rectangle max<=44, full code <=floor(9*44/4)=99."""
from itertools import product,combinations
from pathlib import Path
import numpy as np,json,time,sys,subprocess
from coset_five_normalization import P
from cnf_counter import CNF
from binary_count import binsum,exact,le,ge
F5=list(product(range(3),repeat=5));J=json.load(open('/tmp/a373-all-seven-syndrome-supports.json'))
pairs=list(combinations(range(7),2));hd=lambda a,b:sum(x!=y for x,y in zip(a,b))
scan={(h,m):(k,js) for l in open('/tmp/a373-seven-slice-fast.log') for h,m,k,wh,n,nc,*js in [list(map(int,l.split()))]}
def build(h,m,a,b,cap):
 T0=set(map(tuple,next(x for x in J[h]['supports'] if x['mask']==m)['T']));H=np.array([P[i] for i in J[h]['cols']]);R=np.delete(H,[a,b],axis=0);assert len({tuple(np.array(w)@R%3) for w in F5})==27
 cells={}
 for u,v in product(range(2),repeat=2):
  shift=(u*H[a]+v*H[b])%3
  cells[u,v]=[(u,v)+w for w in F5 if tuple((np.array(w)@R+shift)%3) in T0]
  assert len(cells[u,v])==63
 V=sorted(set().union(*cells.values()));assert len(V)==252
 C=CNF(0);X={w:C.var() for w in V};exact(C,binsum(C,list(X.values())),45)
 for G in cells.values():le(C,binsum(C,[X[w] for w in G]),cap);ge(C,binsum(C,[X[w] for w in G]),max(0,45-3*cap))
 # Translate any nonempty code in tail kernel to include one fixed
 # representative of its (binary cell, syndrome) class, without changing
 # binary symbols. No assumption which group is used.
 roots={}
 for w in V:
  u,v=w[:2];q=tuple((np.array(w[2:])@R+u*H[a]+v*H[b])%3);roots.setdefault((u,v,q),X[w])
 assert len(roots)==28;C.add(*roots.values())
 for x,y in combinations(V,2):
  if hd(x,y)<3:C.add(-X[x],-X[y])
 # Further fixed ternary-coordinate slices of mixed square length6 have
 # ordinary ternary cap38; fixing two more coordinates cap18.
 for k,c in [(1,38),(2,18)]:
  for cc in combinations(range(2,7),k):
   G={}
   for w in V:G.setdefault(tuple(w[i] for i in cc),[]).append(X[w])
   for q in G.values():
    if len(q)>c:le(C,binsum(C,q),c)
 f=Path(f'/tmp/a373-seven-rect-{h}-{m}-{a}-{b}.cnf');C.dump(f);return f,C,X,V
if __name__=='__main__':
 cad,trim,lim=sys.argv[1:4];lim=int(lim);out=[];start=time.monotonic()
 fail=[(h,m) for h,m,rc,*_ in (list(map(int,l.split())) for l in open('/tmp/a373-seven-nested-fast.log')) if rc!=20]
 fail += [(h,m) for l in open('/tmp/a373-seven-slice-fast.log') for h,m,k,*_ in [list(map(int,l.split()))] if k>12]
 for h,m in fail:
  cap,js=scan[h,m]
  # Try up to three known minimum-cap pairs; cap13 exceptions any pair.
  opts=js[:3] if js else [0,1,2]
  for j in opts:
   a,b=pairs[j];f,C,X,V=build(h,m,a,b,cap);pr=f.with_suffix('.drat');o=f.with_suffix('.out');t=time.monotonic()
   with o.open('w') as z:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(pr)],stdout=z).returncode
   ok=False
   if rc==20:
    q=subprocess.run([trim,str(f),str(pr)],capture_output=True,text=True);ok='s VERIFIED' in q.stdout;assert ok
   if rc==10:
    M={int(v) for l in o.read_text().splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0};S=[w for w in V if X[w] in M];assert len(S)==45 and all(hd(x,y)>=3 for x,y in combinations(S,2))
   out.append(dict(h=h,m=m,a=a,b=b,cap=cap,rc=rc,verified=ok,seconds=time.monotonic()-t,words=[''.join(map(str,w)) for w in S] if rc==10 else None))
   print(h,m,a,b,'cap',cap,'rc',rc,'verified',ok,'secs',time.monotonic()-start,flush=True);json.dump(out,open('/tmp/a373-seven-rectangle-sat.json','w'))
   if rc==20:break
 print('total closed',sum(x['rc']==20 for x in out),'sec',time.monotonic()-start)
