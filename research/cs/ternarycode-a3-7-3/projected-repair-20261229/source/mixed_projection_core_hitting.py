"""Exact hereditary projected-coloring core learning; hitting sets bound minimum edits."""
from fixed_projected_coloring import *
from mixed_projection_extension import run
from collections import Counter
def optional(W):
 C=CNF(0);X=[C.var() for _ in W];Y=[[[C.var() for _ in range(3)] for _ in range(2)] for w in W]
 for i,y in enumerate(Y):
  for row in y:
   C.add(-X[i],*row)
   for z in row:C.add(-z,X[i])
   for a,b in itertools.combinations(row,2):C.add(-a,-b)
 for i,j in itertools.combinations(range(len(W)),2):
  d=sum(a!=b for a,b in zip(W[i],W[j]))
  if d==1:
   for c in range(2):
    for t in range(3):C.add(-Y[i][c][t],-Y[j][c][t])
  elif d==2:
   for a,b in itertools.product(range(3),repeat=2):C.add(-Y[i][0][a],-Y[j][0][a],-Y[i][1][b],-Y[j][1][b])
 return C,X
def hits(cores,k):
 # Return one hitting set, branch on smallest uncovered obstruction.
 def rec(B,rem):
  cc=[q for q in cores if not q&B]
  if not cc:return B
  if not rem:return None
  q=min(cc,key=len);count=Counter(i for q in cc for i in q)
  for i in sorted(q,key=lambda i:-count[i]):
   r=rec(B|{i},rem-1)
   if r is not None:return r
  return None
 return rec(set(),k)
if __name__=='__main__':
 i=int(sys.argv[1]);cad=sys.argv[2];trim=sys.argv[3];num=int(sys.argv[4]);K=int(sys.argv[5]);l=open('/tmp/a373-cameron-examples100.txt').read().splitlines()[i];W=sorted({tuple(map(int,w[3:])) for w in l.split()});C,X=optional(W);aix={x:j for j,x in enumerate(X)}
 f=Path(f'/tmp/a373-mixed-proj-{i}-hereditary.cnf');C.dump(f);dummy=Path('/tmp/a373-projection2-dummy.cnf');dummy.write_text('p cnf 1 1\n1 0\n')
 p=subprocess.Popen(['/tmp/a373-incremental-phase',str(dummy),str(f),'/tmp/a373-incremental.slots'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
 cores=[];records=[];lo=0
 def solve(A,lim=3):
  p.stdin.write('S '+str(lim)+' '+str(len(A))+' '+' '.join(str(X[j]) for j in sorted(A))+'\n');p.stdin.flush();rc,*ret=map(int,p.stdout.readline().split())
  return rc,{aix[x] for x in ret} if rc==20 else set()
 for it in range(num):
  D=hits(cores,lo)
  while D is None:
   print('proved min deletions >=',lo+1,'with',len(cores),'cores',flush=True);lo+=1
   if lo>K:break
   D=hits(cores,lo)
  if lo>K:break
  t=time.monotonic();rc,q=solve(set(range(99))-D,5)
  if rc!=20:
   print('candidate',sorted(D),'status',rc,'lower',lo,flush=True);break
  n=len(q);tried=0
  # bounded deletion minimization; each positive-only query may return smaller failed core
  for j in sorted(q):
   if j not in q or tried>=30:continue
   r,s=solve(q-{j},1);tried+=1
   if r==20:q=s
  C0,Y0=build([W[j] for j in sorted(q)]);cf=Path(f'/tmp/a373-mixed-proj-{i}-core-{it}.cnf');C0.dump(cf);rc,ok,sec,o=run(cf,cad,trim,8)
  assert rc==20 and ok,(i,it,rc)
  cores.append(q);records.append(dict(i=it,lower=lo,deleted=sorted(D),oldsize=n,core=sorted(q),verified=ok))
  print(it,'lower',lo,'core',n,'->',len(q),'seconds',round(time.monotonic()-t,3),flush=True);json.dump(records,open(f'/tmp/a373-mixed-proj-{i}-hitting-manifest.json','w'),indent=2)
 p.stdin.write('Q\n');p.stdin.flush();p.wait()
 print('final lower',lo,'cores',len(cores),flush=True)
