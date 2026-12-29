"""Exact complete t=33 case: 33 full ternary prefix fibers and one singleton outlier."""
from itertools import product,combinations
from pathlib import Path
from cnf_counter import CNF
from binary_count import binsum,exact
import json,sys,time,subprocess,tarfile,numpy as np
P=list(product(range(3),repeat=3));T=list(product(range(3),repeat=4));pi={w:i for i,w in enumerate(P)};ti={w:i for i,w in enumerate(T)}
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
def getlines():
 L=set()
 for a in P:
  for v in [(1,b,c) for b,c in product([1,2],repeat=2)]:
   L.add(tuple(sorted(pi[tuple((x+t*y)%3 for x,y in zip(a,v))] for t in range(3))))
 return sorted(L)
L=getlines();assert len(L)==36;N=[{j for j,z in enumerate(T) if hd(y,z)==1} for y in T]
def build():
 C=CNF(0);Y={i:C.var() for i in range(1,81)};X={};Q={}
 for i in Y:
  ok=[j for j,l in enumerate(L) if sum(x!=0 for x in T[i])+min(sum(x!=0 for x in P[v]) for v in l)>=3]
  X[i]={j:C.var() for j in ok};C.add(-Y[i],*X[i].values())
  for z in X[i].values():C.add(-z,Y[i])
  for a,b in combinations(X[i].values(),2):C.add(-a,-b)
  Q[i]={p:C.var() for p in range(27) if any(p in L[j] for j in ok)}
  for p,z in Q[i].items():
   v=[X[i][j] for j in ok if p in L[j]];C.add(-z,*v)
   for x in v:C.add(-x,z)
 C.exact_groups([[z] for z in Y.values()],33)
 allowed=[[j for j,l in enumerate(L) if min(hd(P[a],P[b]) for a in m for b in l)>=2] for m in L]
 assert all(len(q)==2 for q in allowed)
 for i,j in combinations(Y,2):
  d=hd(T[i],T[j])
  if d==1:
   for k,v in X[i].items():C.add(-v,-Y[j],*[X[j][h] for h in allowed[k] if h in X[j]])
  elif d==2:
   for a in set(Q[i])&set(Q[j]):C.add(-Q[i][a],-Q[j][a])
 for i in range(81):
  A=[Y[j] for j in sorted(N[i]) if j in Y]
  if i==0:C.atmost(A,4)
  else:
   C.add(-Y[i],-C.count(A,3));C.atmost(A,7)
  bb=[Y[j] for j in sorted(N[i]|{i}) if j in Y]
  C.atmost(bb,8 if i==0 else 9)
 # Induced 4-cycles cannot be colored by a 3-periodic full-line sequence.
 squares=set()
 for i in range(81):
  for j in range(i+1,81):
   if hd(T[i],T[j])!=2:continue
   q=tuple(sorted({i,j}|(N[i]&N[j])));assert len(q)==4;squares.add(q)
 for q in sorted(squares):
  if 0 not in q:C.add(*[-Y[i] for i in q])
 # Published shortening bounds for suffix-coordinate sections.
 for k in (1,2):
  for cc in combinations(range(4),k):
   for v in product(range(3),repeat=k):
    A=[Y[i] for i in Y if all(T[i][a]==b for a,b in zip(cc,v))];C.atmost(A,12 if k==1 else 5 if not any(v) else 6)
    if k==1:C.add(C.count(A,9))
 # Two fixed prefix symbols: full line contributes at most one word, actual cap18.
 for a,b in combinations(range(3),2):
  for x,y in product(range(3),repeat=2):
   A=[z for i in Y for j,z in X[i].items() if any(P[p][a]==x and P[p][b]==y for p in L[j])]
   # number of lines contributing one selected word, 18 or17 if singleton belongs.
   # binary adder is compact for this large list.
   from binary_count import le
   le(C,binsum(C,A),17 if x==y==0 else 18)
 f=Path('/tmp/a373-full33-triple.cnf');C.dump(f)
 json.dump(dict(Y=Y,X=X,lines=L,tails=T),open('/tmp/a373-full33-triple-map.json','w'))
 return C,Y,X,f
if __name__=='__main__':
 C,Y,X,f=build();print('t33 direct vars',C.n,'clauses',len(C.C),'line choices',sum(map(len,X.values())),flush=True)
 dummy=Path('/tmp/a373-projection2-dummy.cnf');dummy.write_text('p cnf 1 1\n1 0\n');sl=Path('/tmp/a373-full33-triple.slots');sl.write_text(' '.join(map(str,Y.values()))+'\n')
 p=subprocess.Popen(['/tmp/a373-incremental-phase',str(dummy),str(f),str(sl)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
 # Soft phase hints: find old seeds having 33 complete fibers after projecting
 # and translate a minimum-conflict outside word to the singleton origin.
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
  for name in ['orbseed-1.txt','orbseed-2.txt','orbseed-3.txt']:
   W=[tuple(map(int,l)) for l in tar.extractfile(name).read().decode().splitlines() if len(l)==7];F=list(product(range(3),repeat=7));chosen=None
   for cc in combinations(range(7),3):
    pp=list(cc)+[i for i in range(7) if i not in cc];V=[tuple(w[i] for i in pp) for w in W];G={}
    for w in V:G.setdefault(w[3:],[]).append(w[:3])
    if len(G)!=33 or any(len(z)!=3 for z in G.values()):continue
    q=min((sum(hd(w,a)<3 for w in V),a) for a in F if a[3:] not in G);chosen=(V,q[1],q[0]);break
   if chosen is None:continue
   V,a,c=chosen;G={}
   for w in V:
    z=tuple((x-y)%3 for x,y in zip(w,a));G.setdefault(ti[z[3:]],[]).append(pi[z[:3]])
   A={}
   for i,z in G.items():
    if i in X and tuple(sorted(z)) in L:
     j=L.index(tuple(sorted(z)))
     if j in X[i]:A[i]=j
   phase=[y if i in A else -y for i,y in Y.items()]+[v if A.get(i)==j else -v for i,g in X.items() for j,v in g.items()]
   p.stdin.write('P S '+str(len(phase))+' '+' '.join(map(str,phase))+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
   t=time.monotonic();p.stdin.write('S '+sys.argv[1]+' 0\n');p.stdin.flush();rc,*z=map(int,p.stdout.readline().split())
   print(name,'initial conflicts',c,'eligible full',len(A),'rc',rc,'seconds',time.monotonic()-t,flush=True)
   if rc==10:
    M=set(z);W=[(0,)*7]
    for i,g in X.items():
     for j,x in g.items():
      if x in M:W.extend(P[a]+T[i] for a in L[j])
    assert len(W)==100 and all(hd(a,b)>=3 for a,b in combinations(W,2))
    Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',flush=True);break
   if rc==20:print('UNSAT needs independent proof',flush=True);break
 p.stdin.write('Q\n');p.stdin.flush();p.wait()
