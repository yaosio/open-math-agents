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
for p in I.permutations(range(4)):
 for s in I.product((1,2),repeat=4):
  v=R[:,:,list(p)]*np.array(s,dtype=np.int16)
  M=((v[None]+Qn[:,None,None,:])%3)@pw
  for m in M:
   masks=[sum(1<<int(i) for i in a) for a in m];sets.update(masks[:4]);triples.add(tuple(sorted(masks[4:])))
pairs=sorted({p for tr in triples for p in I.permutations(tr)})
print('all six tail sets',len(sets),'closed unordered triples',len(triples),'oriented triples',len(pairs),flush=True)
assert len(pairs)==2592
M=[3000602,3728266,3728273,3757393,3758417,20490657,20529948]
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
results=[]
for mi,m in enumerate(M):
 Cs=components(m);k=len(Cs);t=time.monotonic();print('mask',m,'components',Cs,flush=True)
 # Cross components have prefix d2 or3; color-index disjointness requirements.
 rel={(i,j):set((a%3,b%3) for a,p in enumerate(Cs[i]) for b,q in enumerate(Cs[j]) if dist[p][q]<3) for i in range(k) for j in range(k) if i!=j}
 def compatible(i,x,j,y):return all(not(x[a]&y[b]) for a,b in rel[i,j])
 for root in (tuple(S0),(S0[0],S0[2],S0[1])):
  Ds=[[root]]
  for j in range(1,k):
   V=[(x,) for x in sets] if len(Cs[j])==1 else pairs
   if len(Cs[j])==2:V=[p[:2] for p in V]
   V=sorted(set(x for x in V if compatible(0,root,j,x)))
   Ds.append(V)
  print('domains',list(map(len,Ds)),flush=True)
  @functools.lru_cache(None)
  def supports(i,a,j):return sum(1<<b for b,y in enumerate(Ds[j]) if compatible(i,Ds[i][a],j,y))
  nodes=[0]
  def dfs(todo,assign):
   nodes[0]+=1
   if not todo:return dict(assign)
   i=min(todo,key=lambda i:todo[i].bit_count());L=todo[i];others={j:m for j,m in todo.items() if j!=i}
   while L:
    b=L&-L;L-=b;a=b.bit_length()-1;nexts={j:m&supports(i,a,j) for j,m in others.items()}
    if all(nexts.values()):
     z=dfs(nexts,assign+[(i,a)])
     if z is not None:return z
   return None
  z=dfs({i:(1<<len(Ds[i]))-1 for i in range(1,k)},[(0,0)])
  if z is not None:
   witness={i:Ds[i][a] for i,a in z.items()}
   for i,j in I.combinations(range(k),2):assert compatible(i,witness[i],j,witness[j])
   results.append(dict(mask=m,feasible=True,components=Cs,witness={i:list(witness[i]) for i in witness}))
   print('compatible gluing found',nodes[0],round(time.monotonic()-t,3),flush=True);break
  print('orientation impossible',nodes[0],round(time.monotonic()-t,3),flush=True)
 else:
  results.append(dict(mask=m,feasible=False,components=Cs));print('both orientations impossible',flush=True)
json.dump(results,open(sys.argv[2],'w'),indent=2)
