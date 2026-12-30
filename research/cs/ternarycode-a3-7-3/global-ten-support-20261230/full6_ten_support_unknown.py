"""Exact tail gluing for each of the seven 11-high-cell support orbits.
For isolated >=6 cells choose any size6 tail subset, thus a necessary
relaxation valid even if actual cell is 7/8. Other components exact six.
Only support-level gluing, not a full-code search.
"""
import itertools as I,json,sys,collections,time,functools
import numpy as np
P=list(I.product(range(3),repeat=3));Q=list(I.product(range(3),repeat=4));idx={q:i for i,q in enumerate(Q)}
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
dist=[[D(a,b) for b in P] for a in P];taildist=[[D(a,b) for b in Q] for a in Q]
A=json.load(open(sys.argv[1]))['reps'];reps=[tuple(tuple(w[3:]) for w in words) for _,h,_,_,words in A if h==6];A0=tuple(sorted(tuple(w[3:]) for w in A[10][-1]))
def neigh(S):
 V=[z for z in Q if all(D(z,w)>=2 for w in S)];out=[]
 def rec(A,V):
  if len(A)==6:out.append(tuple(sorted(A)));return
  for i,z in enumerate(V):
   if len(A)+len(V)-i<6:break
   rec(A+[z],[w for w in V[i+1:] if D(z,w)>=3])
 rec([],V);return out
S=[A0]+neigh(A0);assert len(S)==3
Qn=np.array(Q,np.int16);pw=np.array([27,9,3,1],np.int16);R=np.array(reps+S,np.int16)
sets=set();triples=set()
goal=tuple(sum(1<<idx[x] for x in U) for U in S);flip=goal[:1]+goal[1:][::-1]
root_stab=[];swap_count=0
for p in I.permutations(range(4)):
 for s in I.product((1,2),repeat=4):
  v=R[:,:,list(p)]*np.array(s,dtype=np.int16)
  M=((v[None]+Qn[:,None,None,:])%3)@pw
  for ti,m in enumerate(M):
   masks=[sum(1<<int(i) for i in a) for a in m];sets.update(masks[:4]);triples.add(tuple(sorted(masks[4:])))
   if tuple(masks[4:])==goal:
    root_stab.append(tuple(int(x) for x in (((Qn[:,list(p)]*np.array(s)+Qn[ti])%3)@pw)))
   if tuple(masks[4:])==flip:swap_count+=1
pairs=sorted({p for tr in triples for p in I.permutations(tr)})
print('all six tail sets',len(sets),'closed unordered triples',len(triples),'oriented triples',len(pairs),flush=True)
assert len(pairs)==2592 and len(root_stab)==12 and swap_count==12
print('fixed ordered root stabilizer',len(root_stab),'root-flipping isometries',swap_count,flush=True)
M=[]
def components(m):
 left={i for i in range(27) if m>>i&1};Cs=[]
 while left:
  q=[left.pop()];A=q[:]
  while q:
   x=q.pop()
   for y in list(left):
    if dist[x][y]==1:left.remove(y);q.append(y);A.append(y)
  if len(A)==1:Cs.append(A);continue
  adj={x:[y for y in A if dist[x][y]==1] for x in A}
  root=next((x for x in A if len(adj[x])==1),min(A))
  prev=-1;path=[root]
  while len(path)<len(A):
   z=next(y for y in adj[path[-1]] if y!=prev and y not in path);prev=path[-1];path.append(z)
  assert all(dist[x][y]==3 for i,x in enumerate(path) for j,y in enumerate(path) if i<j and (i-j)%3==0)
  Cs.append(path)
 return sorted(Cs,key=lambda x:(-len(x),tuple(x)))
S0=[sum(1<<idx[x] for x in a) for a in S]
# Independently certified upper for residual low cells after only the
# non-singleton components. Singletons may contain 6..8 words; all other
# positions ≤5. Their actual unknown tails need not be chosen: use exact
# or optimistic individual capacities after intersections with known tails.
F=(1<<81)-1
A3=[sum(1<<j for j in range(81) if taildist[i][j]>=3) for i in range(81)]
A2=[sum(1<<j for j in range(81) if taildist[i][j]>=2) for i in range(81)]
def bits(m):
 while m:b=m&-m;m-=b;yield b.bit_length()-1
@functools.lru_cache(None)
def allowed1(m):
 z=F
 for i in bits(m):z&=A2[i]
 return z
@functools.lru_cache(200000)
def clique(m,k):
 if not k:return True
 while m.bit_count()>=k:
  b=m&-m;m-=b;i=b.bit_length()-1
  if clique(m&A3[i],k-1):return True
 return False
def cap(m,k):
 for j in range(min(m.bit_count(),k),0,-1):
  if clique(m,j):return j
 return 0
# Screen all 10-high support geometries by exact component gluing and
# optimistic residual packing bound after nontrivial components.
# Isolated high cells are not enumerated here; a capacity pass is unresolved.
import re
M=[int(x) for x in re.findall(r"mask (\d+)",open(sys.argv[2]).read().split("cardinality 10 masks")[1])]
assert len(M)==60
M=[3728264]
@functools.lru_cache(500000)
def tailcap(m):
 if not m:return 0
 a=1
 for i in bits(m):
  q=m&far[i]
  if q:a=2
  for j in bits(q):
   if q&far[j]:return 3
 return a
far=[sum(1<<j for j in range(27) if dist[i][j]==3) for i in range(27)]
root=tuple(S0)
@functools.lru_cache(200000)
def image(m,g):return sum(1<<g[i] for i in bits(m))
def imtuple(x,g):return tuple(image(m,g) for m in x)
results=[]
for m in M:
 t=time.monotonic();allCs=components(m);Cs=[x for x in allCs if len(x)>1];singles={x[0] for x in allCs if len(x)==1};k=len(Cs);assert k>=1
 high={i for i in range(27) if m>>i&1};maxc=[8 if p in singles else 6 if p in high else 5 for p in range(27)]
 rel={(i,j):set((a%3,b%3) for a,p in enumerate(Cs[i]) for b,q in enumerate(Cs[j]) if dist[p][q]<3) for i in range(k) for j in range(k) if i!=j}
 def comp(i,x,j,y):return all(not(x[a]&y[b]) for a,b in rel[i,j])
 Ds=[[root]]
 for j in range(1,k):
  V=pairs if len(Cs[j])>2 else [p[:2] for p in pairs]
  Ds.append(sorted(set(x for x in V if comp(0,root,j,x))))
 if k>1 and Ds[1]:
  allD=set(Ds[1]);keep=[]
  while allD:
   x=min(allD);orb={imtuple(x,g) for g in root_stab};allD-=orb;keep.append(x)
  Ds[1]=keep
 def pools(i,x):
  R=[]
  for j in range(27):
   b=F
   for a,p in enumerate(Cs[i]):
    v=x[a%3];e=dist[p][j]
    if e==1:b&=allowed1(v)
    elif e==2:b&=~v
   R.append(b)
  return tuple(R)
 Ps=[[pools(i,x) for x in D] for i,D in enumerate(Ds)]
 @functools.lru_cache(None)
 def supports(i,a,j):return sum(1<<b for b,y in enumerate(Ds[j]) if comp(i,Ds[i][a],j,y))
 fixedPlanes=[[6*sum(P[p][i]==a for p in C) for i in range(3) for a in range(3)] for C in Cs]
 @functools.lru_cache(None)
 def state_info(mask):
  fixed={p for i,C in enumerate(Cs) if mask>>i&1 for p in C};active=tuple(p for p in range(27) if p not in fixed)
  groups=[tuple(p for p in active if P[p][i]==a) for i in range(3) for a in range(3)]
  base=[sum(fixedPlanes[j][k] for j in range(len(Cs)) if mask>>j&1) for k in range(9)]
  return active,groups,base,6*len(fixed)
 def bound(ps,mask):
  active,groups,base,total=state_info(mask)
  raw={p:min(ps[p].bit_count(),maxc[p]) for p in active}
  if total+sum(raw.values())<100 or any(raw[p]<6 for p in active if p in high):return False
  def plane(C):
   V=[]
   for i,g in enumerate(groups):
    mm=0;s=0
    for p in g:mm|=ps[p];s+=C[p]
    bound=min(s,mm.bit_count())
    for x,y in I.combinations(g,2):bound=min(bound,s-C[x]-C[y]+(ps[x]|ps[y]).bit_count())
    u=min(38,base[i]+bound)
    if u<26:return False
    V.append(u)
   return min(sum(V[i:i+3]) for i in (0,3,6))>=100
  if not plane(raw):return False
  C={p:cap(ps[p],raw[p]) for p in active}
  if total+sum(C.values())<100 or any(C[p]<6 for p in active if p in high) or not plane(C):return False
  masks=[0]*81
  for p in active:
   for j in bits(ps[p]):masks[j]|=1<<p
  return total+sum(map(tailcap,masks))>=100
 nodes=[0];timeout=[False];wit=[None]
 def dfs(todo,ps,mask,assign):
  nodes[0]+=1
  if nodes[0]%64==0 and time.monotonic()-t>60:timeout[0]=True;return
  if not bound(ps,mask):return
  if not todo:wit[0]=assign;return
  i=min(todo,key=lambda i:todo[i].bit_count());L=todo[i];others={j:m for j,m in todo.items() if j!=i}
  while L and not timeout[0] and wit[0] is None:
   b=L&-L;L-=b;a=b.bit_length()-1;nexts={j:m&supports(i,a,j) for j,m in others.items()}
   if all(nexts.values()):dfs(nexts,tuple(x&y for x,y in zip(ps,Ps[i][a])),mask|1<<i,assign|{i:a})
 dfs({i:(1<<len(Ds[i]))-1 for i in range(1,k)},Ps[0][0],1,{0:0})
 status="PASS_RELAXATION" if wit[0] is not None else "UNKNOWN" if timeout[0] else "EXCLUDED"
 r=dict(mask=m,components=allCs,domains=list(map(len,Ds)),status=status,nodes=nodes[0],seconds=round(time.monotonic()-t,3))
 if wit[0] is not None:r["placement"]={i:Ds[i][a] for i,a in wit[0].items()}
 results.append(r);print(r,flush=True)
 json.dump(results,open(sys.argv[3],"w"),indent=1)
 if time.monotonic()-t>60:pass
print("TOTAL",collections.Counter(x["status"] for x in results),flush=True)
