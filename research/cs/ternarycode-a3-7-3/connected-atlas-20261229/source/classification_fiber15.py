"""Exact ternary7 global extension of each published length5 size15 double-shortened seed."""
from mixed_projection_core_hitting import optional
from projected_ball_prune import F,ix,N,B
from mixed_projection_extension import run
from cnf_counter import CNF
from pathlib import Path
from itertools import combinations,product
import json,subprocess,sys,time
def templates():
 vals=list(map(int,Path('/tmp/a373-0_5_15.txt').read_text().split()));n,n2,n3=vals[:3];assert (n,n2,n3)==(10,0,5);a=3;out=[]
 for j in range(n):
  k=vals[a];a+=1;assert k==15
  W=[F[v] for v in vals[a:a+k]];a+=k
  assert len(set(W))==15 and all(sum(x!=y for x,y in zip(u,v))>=3 for u,v in combinations(W,2));out.append(W)
 assert a==len(vals);return out
def base(mode):
 C,X=optional(F);C.exact_groups([[x] for x in X],100)
 for i in range(243):
  C.atmost([X[j] for j in sorted(B[i])],9);C.add(-X[i],-C.count([X[j] for j in sorted(N[i])],5))
 # All one- or two-fixed-coordinate fibers have allowed lengths 6 or 5.
 for k,cap in [(1,38),(2,18)]:
  for cc in combinations(range(5),k):
   for vals in product(range(3),repeat=k):
    q=[X[i] for i in range(243) if all(F[i][j]==v for j,v in zip(cc,vals))]
    C.atmost(q,cap)
    if k==1:C.add(C.count(q,24))
 names=['/tmp/a373-projected-abstract-atlas-cuts.json']
 if mode=='atlas7':names.append('/tmp/a373-realizable7-pilot-cuts.json')
 for fn in names:
  for q in json.load(open(fn)):C.add(*[-X[i] for i in q])
 return C,X
if __name__=='__main__':
 cad=sys.argv[1];trim=sys.argv[2];lim=int(sys.argv[3]);mode=sys.argv[4];C,X=base(mode);data=[];orig=len(C.C)
 for n,W in enumerate(templates()):
  for w in W:
   p=ix[(0,0)+w[:3]];C.add(X[p]);C.add(245+6*p+w[3]);C.add(245+6*p+3+w[4])
  f=Path(f'/tmp/a373-fiber15-{mode}-{n}.cnf');C.dump(f);rc,ok,sec,o=run(f,cad,trim,lim)
  print(n,mode,C.n,len(C.C),rc,ok,round(sec,3),flush=True)
  if rc==10:
   vals={int(z) for l in o.read_text().splitlines() if l.startswith('v ') for z in l.split()[1:] if z!='0'};A=[]
   for i,p in enumerate(F):
    if X[i] not in vals:continue
    s=tuple(next(t for t in range(3) if 245+6*i+3*j+t in vals) for j in range(2));A.append(p+s)
   assert len(A)==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(A,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n');print('ANSWER verified',flush=True);break
  data.append(dict(case=n,mode=mode,status=rc,verified=ok,sec=sec));json.dump(data,open(f'/tmp/a373-fiber15-{mode}-manifest.json','w'),indent=2);C.C=C.C[:orig]
