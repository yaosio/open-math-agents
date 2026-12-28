from pathlib import Path
# exploratory, only exact witness replay considered proof
exec(open(Path(__file__).resolve().parent/'refine_ternary.py').read().split("for sym in '012':")[0])
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
sym=sys.argv[3] if len(sys.argv)>3 else '0'
idx={j:i for i,j in enumerate(j for j,x in enumerate(w) if x==sym)}
d=DSU(len(idx));clauses=[];contr=None
for j in range(1,n+1):
 p=0;ns=0
 for i in range(j-1,max(-1,j-limit-1),-1):
  p^=1<<int(w[i]);ns+=w[i]==sym
  if p or ns>12:continue
  for E in constraints(w,i,j,sym):
   L=[(idx[a],idx[b]) for a,b in E]
   if not L:contr=(i,j,'no split letter',w[i:j]);break
   if len(L)==1:
    ok,new=d.unite(*L[0],1)
    if not ok:contr=(i,j,'odd mandatory cycle',w[i:j]);break
   else: clauses.append((L,i,j))
  if contr:break
 if contr:break
if contr:print(contr);sys.exit(0)
while True:
 newclauses=[];changed=0
 for es,i,j in clauses:
  L=set();sat=False
  for a,b in es:
   ra,xa=d.find(a);rb,xb=d.find(b)
   if ra==rb:
    if xa^xb:sat=True;break
   else:
    r,s=sorted((ra,rb));L.add((r,s,1^xa^xb))
  if sat:continue
  if any((a,b,c^1) in L for a,b,c in L):continue
  if not L:print('contradiction',i,j);sys.exit(0)
  if len(L)==1:
   ok,new=d.unite(*next(iter(L)))
   if not ok:print('unit conflict',i,j);sys.exit(0)
   changed+=new
  else:newclauses.append((es,i,j))
 clauses=newclauses
 if not changed:break
roots=sorted(set(d.find(i)[0] for i in idx.values()));rootidx={r:i for i,r in enumerate(roots)}
K=len(roots);C=set()
for es,i,j in clauses:
 L=[]
 for a,b in es:
  ra,xa=d.find(a);rb,xb=d.find(b)
  if ra==rb:continue
  r,s=sorted((rootidx[ra],rootidx[rb]));L.append((r,s,1^xa^xb))
 C.add(tuple(sorted(set(L))))
pairs=sorted(set((a,b) for c in C for a,b,v in c));P={p:i+K for i,p in enumerate(pairs)}
row=[];col=[];val=[];LB=[];UB=[]
def add(terms,l,u):
 i=len(LB);LB.append(l);UB.append(u)
 for a,c in terms:row.append(i);col.append(a);val.append(c)
for (a,b),v in P.items():
 add([(a,1),(b,1),(v,-1)],0,np.inf)
 add([(a,1),(b,-1),(v,-1)],-np.inf,0)
 add([(a,-1),(b,1),(v,-1)],-np.inf,0)
 add([(a,1),(b,1),(v,1)],-np.inf,2)
for c in C:
 add([(P[a,b],2*v-1) for a,b,v in c],1-sum(v==0 for a,b,v in c),np.inf)
add([(0,1)],0,0)
print('roots',K,'edge xor',len(pairs),'clauses',len(C),flush=True)
M=K+len(pairs)
r=milp(np.zeros(M),integrality=np.ones(M),bounds=Bounds(0,1),constraints=LinearConstraint(coo_matrix((val,(row,col)),shape=(len(LB),M)).tocsc(),LB,UB),options={'time_limit':60})
print('status',r.status,r.message,flush=True)
if r.x is not None:
 bits=r.x[:K].round().astype(int)
 assert all(any(bits[a]^bits[b]==v for a,b,v in c) for c in C)
 v=''.join(('3' if d.find(idx[j])[1]^bits[rootidx[d.find(idx[j])[0]]] else sym) if c==sym else c for j,c in enumerate(w))
 open('/tmp/shuffle4-thue-milp-'+sym+'.txt','w').write(v)
 print('word',v[:100],flush=True)
