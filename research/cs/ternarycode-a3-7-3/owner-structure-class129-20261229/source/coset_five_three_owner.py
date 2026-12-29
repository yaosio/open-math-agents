"""Three-owned saturated root graph after exact proof that no owner owns four
or five. For 100-word target and outlier count a, at least 38-a roots own3.
If compatibility clique cap s<38-a, rule out that occupancy."""
from coset_five_saturated_owner import *
def analyze(T,s,rule,priority,target=9,solcap=200,cap=500000):
 w,ins,out=model(T,s,tuple(rule['v']),rule['c']);Y=[w(e,out) for e in E];rank={j:i for i,j in enumerate(priority)}
 C={};GP={};local_counts={}
 types=list(combinations(range(5),3))
 for I in types:
  if not all(hd(Y[a],Y[b])>=3 for a,b in combinations(I,2)):continue
  A={}
  for j in I:
   for k in range(5):
    if rank[k]>=rank[j]:continue
    t=sub(E[j],E[k]);A[t]=[w(t,u) for u in ins if all(hd(w(t,u),Y[l])>=3 for l in I)]
  GP[I]=set(A);sol=[]
  def dfs(A,B):
   if len(sol)>solcap:return
   if not A:sol.append(list(B)+[Y[j] for j in I]);return
   k=min(A,key=lambda k:len(A[k]))
   for v in A[k]:
    Q={i:[u for u in L if hd(u,v)>=3] for i,L in A.items() if i!=k}
    if all(Q.values()):dfs(Q,B+[v])
  dfs(A,[])
  local_counts[I]=len(sol)
  if len(sol)>solcap:print('local cap',I,len(sol),flush=True);return None
  C[I]=np.array(sol,dtype=np.int8)
 print('local counts',local_counts,flush=True)
 types=[i for i in C if len(C[i])]
 good={}
 for i,j in product(types,repeat=2):
  for t in P5:
   if not any(t) or t in GP[i] or tuple(-x%3 for x in t) in GP[j]:continue
   A={E[k] for k in i};B={tuple((x+y)%3 for x,y in zip(t,E[k])) for k in j}
   if A&B:continue
   V=(C[j]+np.array(w(t,ins[0]),dtype=np.int8))%3
   # avoid giant broadcast by testing pairs in chunks.
   ok=False
   for a in C[i]:
    D=np.count_nonzero(a[None,:,None,:]!=V[:,None,:,:],axis=-1)
    if np.any(np.all((D==0)|(D>=3),axis=(1,2))):ok=True;break
   good[i,j,t]=ok
 states=[(i,t) for i in types for t in P5];N=len(states);adj=[0]*N
 for a,(i,t) in enumerate(states):
  for b,(j,z) in enumerate(states):
   if good.get((i,j,sub(z,t)),False):adj[a]|=1<<b
 assert all((adj[a]>>b&1)==(adj[b]>>a&1) for a in range(N) for b in range(N))
 print('states',N,'edges',sum(x.bit_count() for x in adj)//2,flush=True)
 nodes=0
 def has(P,k):
  nonlocal nodes;nodes+=1
  if nodes>cap:raise TimeoutError
  if k==0:return True
  if P.bit_count()<k:return False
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
  result=has((1<<N)-1,target)
  print('target',target,'clique possible',result,'nodes',nodes,flush=True)
  return dict(target=target,found=result,nodes=nodes,states=N,local_counts=[(I,n) for I,n in local_counts.items()])
 except TimeoutError:print('clique cap',nodes);return None
if __name__=='__main__':
 import sys,json
 i=int(sys.argv[1]);J=json.load(open('/tmp/a373-coset-five-normalization.json'));r=J[i];T=base+[tuple(r['type'])];s=tuple(r['s'])
 q=next(v for p in ['/tmp/a373-coset-five-owner-fast-94,129,138,144,146.json','/tmp/a373-coset-five-owner-general-38,155,158,159.json'] for v in json.load(open(p)) if v['i']==i)
 assert q['smax']==0
 result=analyze(T,s,q['rule'],q['priority'])
 if result:json.dump(result,open(f'/tmp/a373-coset-five-three-owner-{i}.json','w'))
