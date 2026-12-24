"""Independent verification of the minimized, chronological proof DAG.
The C++ solver's table is used only for search ordering. This verifier
does not load it, and recomputes every terminal and transfer."""
from projection_bound import static,below,bits,add,induced,solved
from rank2 import exact_extreme
from disk_oracle import normalize
from itertools import combinations
import sys,time
def inclusion(p,q):
 n=len(p);B=below(p);C=below(q);d=[(p[i].bit_count(),B[i].bit_count())for i in range(n)];e=[(q[i].bit_count(),C[i].bit_count())for i in range(n)]
 cand=[[j for j in range(n)if d[i][0]<=e[j][0] and d[i][1]<=e[j][1]]for i in range(n)]
 if any(not a for a in cand):return None
 order=sorted(range(n),key=lambda i:len(cand[i]));f=[-1]*n
 def go(z,used):
  if z==n:return True
  i=order[z]
  for j in cand[i]:
   if used>>j&1:continue
   if any(f[u]>=0 and ((p[i]>>u&1 and not(q[j]>>f[u]&1)) or (p[u]>>i&1 and not(q[f[u]]>>j&1)))for u in order[:z]):continue
   f[i]=j
   if go(z+1,used|(1<<j)):return True
   f[i]=-1
  return False
 if go(0,0):return f
 return None
def hard_ref(p,k,v,j):
 p,k=normalize(tuple(p),k)
 q,h,w=nodes[j]
 assert len(p)==len(q) and k==h and w>=v
 f=inclusion(p,q)
 if f is None and k==len(q)+1-k: f=inclusion(below(p),q)
 assert f is not None,(p,k,v,j,q,w)
 return f
nodes=[];t=time.time()
for l in open(sys.argv[1]):
 a=l.split();i,n,k,v=map(int,a[:4]);p=tuple(map(int,a[4:4+n]));tag=a[4+n];extra=list(map(int,a[5+n:]))
 assert i==len(nodes) and v>=1 and 1<=k<=n and not solved(p,k)
 assert all(not(q>>x&1)and q<(1<<n) and all(p[y]&~q==0 for y in bits(q))for x,q in enumerate(p))
 if tag=='S':assert static(p,k)>=v
 elif tag=='E':
  e=exact_extreme(p,k);assert e is not None and e>=v
 elif tag=='Z':assert v==1
 elif tag=='P':
  D,U,c,j=extra;assert D&U==0 and D|U<(1<<n) and j<i
  B=below(p)
  assert all(B[x]&~D==0 for x in bits(D))and all(p[x]&~U==0 for x in bits(U))
  assert c==sum(not(p[x]&~U)for x in bits(D))+sum(not(B[x]&~D)for x in bits(U))
  hard_ref(induced(p,((1<<n)-1)&~(D|U)),k-D.bit_count(),v-c,j)
 elif tag=='B':
  assert v>=2
  m,*rs=extra;assert len(rs)==4*m
  B=below(p);classes=[(p[x],B[x])for x in range(n)]
  types={(tuple(sorted((classes[a],classes[b]))))for a,b in combinations(range(n),2)if not((p[a]|B[a])>>b&1)}
  covered=set()
  for a,b,side,j in zip(*[iter(rs)]*4):
   assert 0<=a<b<n and not((p[a]|B[a])>>b&1) and j<i and side in (0,1)
   typ=tuple(sorted((classes[a],classes[b])));assert typ not in covered;covered.add(typ)
   hard_ref(add(p,a,b)if side==0 else add(p,b,a),k,v-1,j)
  assert types==covered
 else:raise ValueError(tag)
 nodes.append((p,k,v))
 if len(nodes)%2000==0:print('checked',len(nodes),'sec',round(time.time()-t,2),flush=True)
targets={}
for l in open(sys.argv[2]):
 i,n,k,v,*p=map(int,l.split());targets[i]=(p,k,v)
count=0
for l in open(sys.argv[3]):
 a=l.split()
 if a[0]=='TARGET':
  i,j,_=map(int,a[1:])
  if j>=0:hard_ref(*targets[i],j);count+=1
print('VERIFIED DAG',len(nodes),'nodes; requested targets',count,'sec',round(time.time()-t,2))
