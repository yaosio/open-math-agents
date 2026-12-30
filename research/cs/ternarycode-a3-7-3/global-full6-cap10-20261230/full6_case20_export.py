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
root_stab=[];flips=[];swap_count=0
for p in I.permutations(range(4)):
 for s in I.product((1,2),repeat=4):
  v=R[:,:,list(p)]*np.array(s,dtype=np.int16)
  M=((v[None]+Qn[:,None,None,:])%3)@pw
  for ti,m in enumerate(M):
   masks=[sum(1<<int(i) for i in a) for a in m];sets.update(masks[:4]);triples.add(tuple(sorted(masks[4:])))
   if tuple(masks[4:])==goal:
    root_stab.append(tuple(int(x) for x in (((Qn[:,list(p)]*np.array(s)+Qn[ti])%3)@pw)))
   if tuple(masks[4:])==flip:
    swap_count+=1;flips.append(tuple(int(x) for x in (((Qn[:,list(p)]*np.array(s)+Qn[ti])%3)@pw)))
pairs=sorted({p for tr in triples for p in I.permutations(tr)})
print('all six tail sets',len(sets),'closed unordered triples',len(triples),'oriented triples',len(pairs),flush=True)
assert len(pairs)==2592 and len(root_stab)==12 and swap_count==12
print('fixed ordered root stabilizer',len(root_stab),'root-flipping isometries',swap_count,flush=True)
M=[20529948]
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
m=20529948;Cs=[x for x in components(m) if len(x)>1]
f=lambda p:(2-p[0],(1,2,0)[p[2]],(2,0,1)[p[1]])
pf=[P.index(f(p)) for p in P]
print("prefix maps",[[pf[x] for x in c] for c in Cs],Cs)
assert all([pf[x] for x in c]==c[::-1] for c in Cs)
root=tuple(S0);rel=set((a%3,b%3) for a,p in enumerate(Cs[0]) for b,q in enumerate(Cs[1]) if dist[p][q]<3)
D=[p for p in pairs if all(not(root[a]&p[b]) for a,b in rel)]
@functools.lru_cache(None)
def image(m,g):return sum(1<<g[i] for i in bits(m))
def imtuple(x,g):return tuple(image(m,g) for m in x)
dom=set(D);keep=[];idx={}
while dom:
 x=min(dom);orb={imtuple(x,g) for g in root_stab};dom-=orb
 for y in orb:idx[y]=len(keep)
 keep.append(x)
assert len(keep)==21
for i,x in enumerate(keep):
 y=imtuple((x[0],x[2],x[1]),flips[0]);print(i,"prefix+tail reversal equivalent",idx[y])
x=keep[20]
fixed={p:root[j%3] for j,p in enumerate(Cs[0])};fixed.update({p:x[j%3] for j,p in enumerate(Cs[1])})
single=[p for p in range(27) if m>>p&1 and p not in fixed]
with open(sys.argv[2],"w") as f:
 print(len(fixed),len(single),len(sets),file=f)
 for p,m in sorted(fixed.items()):print(p,m,file=f)
 print(*single,file=f)
 for v in sorted(sets):print(v,file=f)
