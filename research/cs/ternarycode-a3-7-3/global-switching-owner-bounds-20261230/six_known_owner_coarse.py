"""General owner-overlap CSP for six selected clean q1/q2 sections.
This is a necessary relaxation, not a full code census. k variable.
"""
import sys,itertools
from collections import Counter,defaultdict
K=int(sys.argv[1]);assert K<=8
E=defaultdict(set)
for l in open(sys.argv[2]):
 if l.startswith('edge '):
  _,a,b,*rest=l.split();E[1,1,0].add((int(a),int(b)))
for l in open(sys.argv[3]):
 if not l.startswith('edge '):continue
 a,b,*z,n=map(int,l.split()[1:]);ka=1+(a>=92);kb=1+(b>=92)
 r=ka+kb;rows=[[] for _ in range(r)]
 for c in z:
  ds=[]
  for _ in range(r):ds.append(c%5);c//=5
  for i,x in enumerate(ds[::-1]):rows[i].append(x)
 E[ka,kb,sum(rows[i]==rows[j] for i in range(ka) for j in range(ka,r))].add((a,b))
def possible(M):
 C={}
 for i,j in itertools.combinations(range(6),2):
  a,b=M[i],M[j];v=E[a.bit_count(),b.bit_count(),(a&b).bit_count()]
  if not v:return False
  C[i,j]=v;C[j,i]={(y,x) for x,y in v}
 domains={i:set.intersection(*[{a for a,b in C[i,j]} for j in range(6) if j!=i]) for i in range(6)}
 def rec(U,A):
  if not U:return A.copy()
  i=min(U,key=lambda i:len(domains[i]))
  for a in domains[i]:
   if all((a,b) in C[i,j] for j,b in A.items()):
    A[i]=a;q=rec(U-{i},A)
    if q:return q
    del A[i]
  return None
 return rec(set(range(6)),{})
P=list(itertools.permutations(range(K)))
pm=[[sum(1<<p[i] for i in range(K) if m>>i&1) for m in range(1<<K)] for p in P]
seen=set();good=[];count=0;norbit=0
for M in itertools.combinations([m for m in range(1,1<<K) if m.bit_count()<=2],6):
 if any(sum(m>>j&1 for m in M)>3 for j in range(K)):continue
 if sum(m.bit_count()==1 for m in M)>3:continue
 count+=1
 if M in seen:continue
 norbit+=1
 orbit={tuple(sorted(p[m] for m in M)) for p in pm};seen.update(orbit)
 if q:=possible(M):good.append((M,q));print('owner survivor',M,q,flush=True)
print('physical label tuples',count,'orbits',norbit,'literal covered by canon',len(seen),'surviving orbits',len(good))
