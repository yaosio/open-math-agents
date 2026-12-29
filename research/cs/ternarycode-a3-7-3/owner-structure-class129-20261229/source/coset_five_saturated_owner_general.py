"""Exact owner saturation graph; generalizes helper's class146 proof.
Assign each selected outlier to first missing neighbor in fixed priority.
A Hall obstruction on negative axis k first rules out five-owned root.
Four-owned root must have occupied all guaranteed higher-priority halo
tails; enumerate local lifts exactly, then use a necessary compatibility graph.
If graph clique number <=s, a-3(a-19)<=s, hence a>=ceil((57-s)/2).
"""
from coset_five_fullstar_hall import *
from math import ceil
from itertools import permutations,combinations
import time
P5=[t for t in product(range(3),repeat=5) if sum(t)%3==0]
E=[tuple(int(i==j) for i in range(5)) for j in range(5)]
def model(T,s,v,c):
 ins=[i for i,u in enumerate(T) if dot(v,u)==c];assert len(ins)==4
 out=next(i for i in range(5) if i not in ins);r=(dot(v,T[out])-c)%3;v=tuple(r*x%3 for x in v)
 H=[P[i] for i in s];H=[tuple((dot(v,w) or 1)*x%3 for x in w) for w in H]
 free=[i for i,w in enumerate(H) if not dot(v,w)];tail=[i for i in range(7) if i not in free]
 assert len(free)==2 and len(tail)==5
 T0=[sub(u,T[ins[0]]) for u in T];Hf=[H[i] for i in free];Ht=[H[i] for i in tail]
 pre={tuple(sum(a*w[j] for a,w in zip(p,Hf))%3 for j in range(3)):p for p in product(range(3),repeat=2)};assert len(pre)==9
 def w(z,i):
  u=tuple(sum(a*q[j] for a,q in zip(z,Ht))%3 for j in range(3));return pre[sub(T0[i],u)]+z
 return w,ins,out
def prove(T,s,rule,priority,cap=100000,solcap=64):
 w,ins,out=model(T,s,tuple(rule['v']),rule['c']);Y=[w(e,out) for e in E];rank={j:i for i,j in enumerate(priority)}
 
 if not all(hd(a,b)>=3 for a,b in combinations(Y,2)):return None
 # Independently test the full-owner ten guaranteed halos for this priority.
 A={}
 for j,k in permutations(range(5),2):
  if rank[k]>=rank[j]:continue
  t=sub(E[j],E[k]);A[t]=[w(t,u) for u in ins if all(hd(w(t,u),y)>=3 for y in Y)]
 def full(A):
  if not A:return True
  k=min(A,key=lambda k:len(A[k]))
  for v in A[k]:
   Q={i:[z for z in L if hd(v,z)>=3] for i,L in A.items() if i!=k}
   if all(Q.values()) and full(Q):return True
  return False
 if full(A):return None
 C={};GP={};local_counts={}
 for omit in range(5):
  A={}
  for j,k in permutations(range(5),2):
   if j==omit or rank[k]>=rank[j]:continue
   t=sub(E[j],E[k]);A[t]=[w(t,u) for u in ins if all(hd(w(t,u),Y[l])>=3 for l in range(5) if l!=omit)]
  GP[omit]=set(A);sol=[]
  def dfs(A,B):
   if len(sol)>solcap:return
   if not A:sol.append(list(B)+[Y[j] for j in range(5) if j!=omit]);return
   k=min(A,key=lambda k:len(A[k]))
   for v in A[k]:
    Q={i:[u for u in L if hd(u,v)>=3] for i,L in A.items() if i!=k}
    if all(Q.values()):dfs(Q,B+[v])
  dfs(A,[])
  if len(sol)>solcap:return None
  C[omit]=np.array(sol,dtype=np.int8);local_counts[omit]=len(sol)
 types=[i for i in range(5) if len(C[i])]
 good={};relcounts={}
 for i,j in product(types,repeat=2):
  for t in P5:
   if not any(t) or t in GP[i] or tuple(-x%3 for x in t) in GP[j]:continue
   A={E[k] for k in range(5) if k!=i};B={tuple((x+y)%3 for x,y in zip(t,E[k])) for k in range(5) if k!=j}
   if A&B:continue
   # translate by kernel word with syndrome 0 in the normalized plane.
   V=(C[j]+np.array(w(t,ins[0]),dtype=np.int8))%3
   D=np.count_nonzero(C[i][:,None,:,None,:]!=V[None,:,None,:,:],axis=-1)
   good[i,j,t]=bool(np.any(np.all((D==0)|(D>=3),axis=(2,3))))
  relcounts[f'{i},{j}']=sum(v for (a,b,t),v in good.items() if a==i and b==j)
 states=[(i,t) for i in types for t in P5];N=len(states);adj=[0]*N
 for a,(i,t) in enumerate(states):
  for b,(j,z) in enumerate(states):
   if good.get((i,j,sub(z,t)),False):adj[a]|=1<<b
 assert all((adj[a]>>b&1)==(adj[b]>>a&1) for a in range(N) for b in range(N))
 nodes=0
 def has(P,k):
  nonlocal nodes;nodes+=1
  if nodes>cap:raise TimeoutError
  if k==0:return True
  if P.bit_count()<k:return False
  # greedy coloring of the compatible graph; each color is independent.
  z=P;ncol=0
  while z and ncol<k:
   ncol+=1;q=z
   while q:
    b=q&-q;i=b.bit_length()-1;q^=b;z^=b;q&=~adj[i]
  if ncol<k:return False
  while P.bit_count()>=k:
   b=P&-P;a=b.bit_length()-1;P^=b
   if has(P&adj[a],k-1):return True
  return False
 try:
  if has((1<<N)-1,5):return dict(priority=priority,local_counts=local_counts,relative_counts=relcounts,smax=None,nodes=nodes,lower=26)
  smax=4
  while smax and not has((1<<N)-1,smax):smax-=1
  return dict(priority=priority,local_counts=local_counts,relative_counts=relcounts,smax=smax,nodes=nodes,lower=ceil((57-smax)/2))
 except TimeoutError:return None
if __name__=='__main__':
 J=json.load(open('/tmp/a373-coset-five-normalization.json'));import sys
 ids=list(map(int,sys.argv[1].split(',')));out=[];t=time.monotonic()
 for i in ids:
  r=J[i];T=base+[tuple(r['type'])];s=tuple(r['s']);rules=[dict(v=v,c=c,out=next(i for i,u in enumerate(T) if dot(v,u)!=c)) for v in P if sum(dot(v,P[j])!=0 for j in s)==5 for c in range(3) if sum(dot(v,u)==c for u in T)==4];best=None
  for rule in rules:
   for p in permutations(range(5)):
    if len(sys.argv)>2 and sys.argv[2]=='one' and p!=(0,4,2,1,3):continue
    z=prove(T,s,rule,p)
    if z and (best is None or z['lower']>best['lower']):
     best=dict(i=i,rule=rule,**z);print('best',best,flush=True)
    if best and best['lower']>=28:break
   if best and best['lower']>=28:break
  if best:out.append(best)
  print('case',i,'best',best,'elapsed',time.monotonic()-t,flush=True)
  json.dump(out,open(f'/tmp/a373-coset-five-owner-general-{sys.argv[1]}.json','w'))
