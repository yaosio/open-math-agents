"""Symbolic master joining all tail capacities under a bounded number of removed original full groups.
Exact necessary constraints; candidate completions checked separately.
"""
import subprocess
from full_fiber_repair import *
from tail_fiber_master import CNF,T,P,N,ti,hd
from binary_count import binsum,exact,le,ge
from itertools import permutations
def build(name,A,blocks,grp,kmin,kmax):
 C=CNF(0);D=[C.var() for _ in range(33)];Z=[[C.var() for _ in range(3)] for i in range(81)]
 ge(C,binsum(C,D),kmin);le(C,binsum(C,D),kmax)
 exact(C,binsum(C,[z for row in Z for z in row]),100);le(C,binsum(C,[z[2] for z in Z]),29)
 old={}
 for w,g in zip(A,grp):old[int(w[3:]@weights[3:])]=int(g)
 P0=list(product(range(3),repeat=3));Q=[[] for _ in range(4)]
 for k in (1,2,3):Q[k]=[q for q in combinations(range(27),k) if all(hd(P0[a],P0[b])==3 for a,b in combinations(q,2))]
 gates={}
 def gate(b):
  if b not in gates:
   q=[D[j] for j in range(33) if b>>j&1];z=C.var();gates[b]=z
   for x in q:C.add(-z,x)
   C.add(z,*[-x for x in q])
  return gates[b]
 for i in range(81):
  C.add(-Z[i][1],Z[i][0]);C.add(-Z[i][2],Z[i][1]);keep=-D[old[i]] if i in old else None
  if keep:C.add(-keep,Z[i][2])
  for k in (1,2,3):
   B={__import__('functools').reduce(lambda a,j:a|blocks[81*j+i],qq,0) for qq in Q[k]}
   B={b for b in B if b.bit_count()<=kmax}
   minimal=[]
   for b in sorted(B,key=int.bit_count):
    if not any(a&b==a for a in minimal):minimal.append(b)
   C.add(-Z[i][k-1],*([keep] if keep else []),*[gate(b) for b in minimal])
 # Global tail-ball volume, slice bounds, heavy-neighbor resources.
 for i in range(81):
  A0=[x for j in sorted(N[i]) for x in Z[j]]
  for k in range(1,4):C.add(-Z[i][k-1],-C.count(A0,28-7*k))
  G=[Z[j][2] for j in sorted(N[i])]
  C.atmost(G,7);C.add(-Z[i][0],-C.count(G,5));C.add(-Z[i][1],-C.count(G,3))
  # double resource 3f+d<=6 (full neighbors contribute 3, double-only1).
  BB=[Z[j][1] for j in sorted(N[i])]+[Z[j][2] for j in sorted(N[i])]*2
  C.add(-Z[i][1],-C.count(BB,7))
 for k,cap in ((1,38),(2,18),(3,9)):
  for cc in combinations(range(4),k):
   for vals in product(range(3),repeat=k):
    q=[x for i,y in enumerate(T) if all(y[j]==v for j,v in zip(cc,vals)) for x in Z[i]]
    C.atmost(q,cap)
    if k==1:C.add(C.count(q,24))
 # All rooted full-star forbidden profiles as previously independently certified.
 atlas=json.load(open('/tmp/a373-tail-star-atlas.json'));known=set()
 for n in range(4):
  for q in atlas[str((3,n))]['extra']:
   profiles={tuple(sum([list(p) if not(m>>j&1) else list(p)[::-1] for j,p in enumerate(a)],[])) for a in permutations(q) for m in range(16)}
   for i,y in enumerate(T):
    nn=[]
    for j in range(4):
     for t in (1,2):
      v=list(y);v[j]=(v[j]+t)%3;nn.append(ti[tuple(v)])
    for p in profiles:
     a=[Z[i][n-1]] if n else [];a += [Z[j][b-1] for j,b in zip(nn,p) if b];known.add(tuple(sorted(a)))
 for q in known:C.add(*[-x for x in q])
 for q in json.load(open('/tmp/a373-full-path-cuts.json')):C.add(*[-Z[i][2] for i in q])
 f=Path(f'/tmp/a373-fiber-group-master-{name}-{kmin}-{kmax}.cnf');C.dump(f);json.dump(dict(D=D,Z=Z),open(str(f)+'.map.json','w'));print(name,kmin,kmax,'gates',len(gates),'vars',C.n,'clauses',len(C.C),flush=True)
 return f
if __name__=='__main__':
 kmin,kmax=map(int,sys.argv[1:3]);target=sys.argv[3];cad=sys.argv[4]
 for name,cc,A,blocks,grp in prepare():
  if target not in name:continue
  f=build(name,A,blocks,grp,kmin,kmax)
  t=time.monotonic()
  with f.with_suffix('.out').open('w') as o:rc=subprocess.run([cad,'-q','-t','25',str(f),str(f.with_suffix('.drat'))],stdout=o).returncode
  print('master',rc,'seconds',time.monotonic()-t,flush=True)
