"""Constructive branch: fix unique published ternary length6 size38 distance3 code,
then try completing two slices to total100. Credit Östergård (public code data).
"""
from itertools import product,combinations
from cnf_counter import CNF
from binary_count import binsum,exact,le,ge
from pathlib import Path
import numpy as np,json,sys,subprocess,time
ids=[0,13,44,46,78,114,131,139,144,170,201,232,236,258,263,274,305,307,325,362,376,399,408,450,473,493,522,563,572,591,607,638,640,659,670,676,701,708]
F=list(product(range(3),repeat=6));W=[F[i] for i in ids];d=lambda a,b:sum(x!=y for x,y in zip(a,b));assert len(W)==38 and all(d(a,b)>=3 for a,b in combinations(W,2))
V=[w for w in F if all(d(w,a)>=2 for a in W)]
def build(mode):
 C=CNF(0);X={(i,w):C.var() for i in (1,2) for w in V}
 exact(C,binsum(C,list(X.values())),62)
 for i in (1,2):
  B=[X[i,w] for w in V];le(C,binsum(C,B),38);ge(C,binsum(C,B),24)
 for a,b in combinations(X,2):
  if d(a[1],b[1])+(a[0]!=b[0])<3:C.add(-X[a],-X[b])
 # Strengthen with all global coordinate slices across fixed+variable code.
 A=[(0,)+w for w in W]
 for k,m in ((1,38),(2,18),(3,9)):
  for cc in combinations(range(7),k):
   for q in product(range(3),repeat=k):
    n=sum(all(w[j]==s for j,s in zip(cc,q)) for w in A);B=[x for (i,w),x in X.items() if all(((i,)+w)[j]==s for j,s in zip(cc,q))]
    if not B:continue
    le(C,binsum(C,B),m-n)
    if k==1 and n<24:ge(C,binsum(C,B),24-n)
 if mode=='no':
  from no_triple_lines import lines
  FF=list(product(range(3),repeat=7));old=set(A);Y={(i,)+w:x for (i,w),x in X.items()}
  for q in lines():
   L=[FF[i] for i in q]
   if all(w in Y or w in old for w in L):C.add(*[-Y[w] for w in L if w in Y])
 return C,X
if __name__=='__main__':
 mode,lim,cad,trim=sys.argv[1:];C,X=build(mode);print('mode',mode,'eligible tail words',len(V),'vars',C.n,'clauses',len(C.C),flush=True)
 f=Path(f'/tmp/a373-unique38-lift-{mode}.cnf');C.dump(f);p=f.with_suffix('.drat');o=f.with_suffix('.out');v=f.with_suffix('.verify');t=time.monotonic()
 with o.open('w') as a:rc=subprocess.run([cad,'-q','-t',lim,str(f),str(p)],stdout=a).returncode
 print('rc',rc,'sec',time.monotonic()-t,flush=True)
 if rc==20:
  with v.open('w') as a:subprocess.run([trim,str(f),str(p)],stdout=a,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in v.read_text();print('independently verified UNSAT',flush=True)
 if rc==10:
  S={int(x) for l in o.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0};A=[(0,)+w for w in W]+[(i,)+w for (i,w),x in X.items() if x in S];assert len(A)==100 and all(d(a,b)>=3 for a,b in combinations(A,2));Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n');print('ANSWER verified',flush=True)
