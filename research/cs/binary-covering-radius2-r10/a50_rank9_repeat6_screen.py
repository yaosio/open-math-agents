from collections import Counter,deque
from itertools import combinations
G=[1,2,4,8,16,31]
def span(S):
 A={0};a=min(S)
 for s in S:A|={z^s^a for z in A}
 return A
def case(S,off,sep):
 e=[0,(1<<sep)-1];bad={x^y for x in e for y in [0,*G]};good=set(range(32))-bad
 edges=[(y,z,i)for i,g in enumerate(G) for y in range(32)if y<(z:=y^g)and(y in good or z in good)]
 E={tuple(sorted((y,z))):j for j,(y,z,i)in enumerate(edges)};P=list(range(len(edges)))
 def root(a):
  while P[a]!=a:P[a]=P[P[a]];a=P[a]
  return a
 def join(a,b):P[root(a)]=root(b)
 aff=span(S);plane=set()
 for X in combinations(S,4):
  a,b,c,d=X
  if a^b^c^d==0:plane={0,a^b,a^c,a^d};break
 if len(aff)<=8:
  t=next(x for x in range(1,16)if all((x&z).bit_count()%2==0 for z in aff));col=(t&min(S)).bit_count()%2
  A=[[]for _ in range(32)]
  for y,z,i in edges:
   v=col^((t&off).bit_count()%2 if i==5 else 0);A[y].append((z,v));A[z].append((y,v))
  val=[None]*32;consistent=True;M=0
  for y in range(32):
   if val[y]is not None:continue
   val[y]=0;Q=[y]
   for u in Q:
    for v,w in A[u]:
     if val[v]is None:val[v]=val[u]^w;Q.append(v)
     elif val[v]!=val[u]^w:consistent=False
   M=max(M,len(Q))
  # If consistent and linear generator labels, then this gives one big affine hyperplane.
  return (not consistent or ((t&off).bit_count()%2==0 and M>=27)),('rank3',consistent,M)
 for i,j in combinations(range(6),2):
  for y in range(32):
   Q={y,y^G[i],y^G[j],y^G[i]^G[j]}
   if len(Q&good)<(4 if plane else 3):continue
   x=y^G[i];z=y^G[j];w=x^G[j]
   join(E[tuple(sorted([y,x]))],E[tuple(sorted([z,w]))]);join(E[tuple(sorted([y,z]))],E[tuple(sorted([x,w]))])
 # project fixed offsets by quotient of plane direction (or identity for Sidon).
 def proj(x):return min(x^a for a in (plane or {0}))
 A=[[]for _ in range(32)]
 for j,(y,z,i)in enumerate(edges):
  v=proj(off if i==5 else 0);A[y].append((z,1<<root(j),v));A[z].append((y,1<<root(j),v))
 comp=[-1]*32;sig=[0]*32;ofs=[0]*32;H=[]
 for y in range(32):
  if comp[y]>=0:continue
  c=len(H);comp[y]=c;Q=[y]
  for u in Q:
   for v,s,t in A[u]:
    if comp[v]<0:comp[v]=c;sig[v]=sig[u]^s;ofs[v]=proj(ofs[u]^t);Q.append(v)
  H.append(len(Q))
 ds={0,*G,*[a^b for a,b in combinations(G,2)]};results=[]
 for d in set(range(32))-ds:
  C=Counter();unk=0
  for y in range(32):
   z=y^d
   if z<y:continue
   if comp[y]==comp[z]:C[(sig[y]^sig[z],proj(ofs[y]^ofs[z]))]+=1
   else:unk+=1
  extra=2+(e[0]!=e[1] and e[0]^e[1]==d)
  if plane:
   # One largest equality group must inhabit one quotient cell of size4, so other 3 cells need 12 reps.
   no=16+extra-max(C.values(),default=0)<12
   results.append((no,d,max(C.values(),default=0),unk))
  else:
   no=len(C)+unk+extra<16
   results.append((no,d,len(C)+unk+extra,unk))
 return any(r[0]for r in results),('plane'if plane else 'Sidon',min(results,key=lambda x:(not x[0],x[2])),H,len(set(root(i)for i in range(len(P)))))
for l in open('a50-rank9-repeat-shapes.in'):
 i,q,off,*T=map(int,l.split())
 if q==6:
  S=set(range(16))-set(T)
  print(i,off,[case(S,off,d)for d in range(4)],flush=True)
