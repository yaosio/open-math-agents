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
results=[]
for mi,m in enumerate(M):
 allCs=components(m);Cs=[x for x in allCs if len(x)>1];singles={x[0] for x in allCs if len(x)==1}
 k=len(Cs);fixed=set(sum(Cs,[]));left=[j for j in range(27) if j not in fixed]
 t=time.monotonic();base=6*len(fixed);threshold=100-base
 maxc=[8 if j in singles else 5 for j in left];print("mask",m,"components",allCs,"fixed high count",len(fixed),"needed residual",threshold,flush=True)
 rel={(i,j):set((a%3,b%3) for a,p in enumerate(Cs[i]) for b,q in enumerate(Cs[j]) if dist[p][q]<3) for i in range(k) for j in range(k) if i!=j}
 def compatible(i,x,j,y):return all(not(x[a]&y[b]) for a,b in rel[i,j])
 def pools(i,x):
  R=[]
  for j in left:
   b=F
   for a,p in enumerate(Cs[i]):
    v=x[a%3];e=dist[p][j]
    if e==1:b&=allowed1(v)
    elif e==2:b&=~v
   R.append(b)
  return tuple(R)
 survivors=0;maxraw=0;maxexact=0;nodes=0;snodes=0;passes=0;timeout=False;singleton_witness=None
 for root in (tuple(S0),):
  Ds=[[root]]
  for j in range(1,k):
   V=pairs if len(Cs[j])>2 else [p[:2] for p in pairs]
   Ds.append(sorted(set(x for x in V if compatible(0,root,j,x))))
  print("domains before root orbit quotient",list(map(len,Ds)),flush=True)
  @functools.lru_cache(200000)
  def image(m,g):return sum(1<<g[i] for i in bits(m))
  def imtuple(x,g):return tuple(image(m,g) for m in x)
  dom=set(Ds[1]);keep=[]
  while dom:
   x=min(dom);orbit={imtuple(x,g) for g in root_stab};assert orbit<=set(Ds[1])
   dom-=orbit;keep.append(x)
  Ds[1]=keep
  print("domains after root orbit quotient",list(map(len,Ds)),flush=True)
  Ps=[[pools(i,x) for x in D] for i,D in enumerate(Ds)]
  @functools.lru_cache(None)
  def supports(i,a,j):return sum(1<<b for b,y in enumerate(Ds[j]) if compatible(i,Ds[i][a],j,y))
  @functools.lru_cache(100000)
  def six_candidates(m):
   if m.bit_count()>40:return tuple(x for x in sets if x&m==x)
   out=[]
   def rec(q,p,k):
    if not k:out.append(q);return
    while p.bit_count()>=k:
     b=p&-p;p-=b;i=b.bit_length()-1;rec(q|b,p&A3[i],k-1)
   rec(0,m,6);return tuple(out)
  plane_groups=[[j for j,p in enumerate(left) if P[p][i]==a] for i in range(3) for a in range(3)]
  fixedplanes=[6*sum(P[p][i]==a for p in fixed) for i in range(3) for a in range(3)]
  planes_of={j:tuple(3*i+P[p][i] for i in range(3)) for j,p in enumerate(left)}
  def marginal_bound(ps,caps,groups,saved_by_pos,use_hall=False):
   # Every size100 code has each coordinate-symbol section in [26,38]
   # from mixed(1,6) cap74 and ternary A3(6,3) cap38.
   vals=fixedplanes[:]
   for j,v in saved_by_pos.items():
    for k in planes_of[j]:vals[k]+=v
   for k,group in enumerate(groups):
    mm=0;cc=0
    for j in group:mm|=ps[j];cc+=caps[j]
    u=min(cc,mm.bit_count())
    if use_hall and len(group)>1:
     # All tails in this plane are distinct; min over subsets gives
     # exact b-matching upper. Stop early if plane cannot reach 26.
     # At most nine active prefix cells; pairs cover cheap bottlenecks.
     for i,j in I.combinations(group,2):
      u=min(u,cc-caps[i]-caps[j]+(ps[i]|ps[j]).bit_count())
     if vals[k]+u<26:return -1
    vals[k]=min(38,vals[k]+u)
    if vals[k]<26:return -1
   return min(sum(vals[i:i+3]) for i in (0,3,6))
  @functools.lru_cache(None)
  def active_for(rem):
   active=tuple(j for j,p in enumerate(left) if p not in singles or j in rem)
   groups=tuple(tuple(j for j in g if j in active) for g in plane_groups)
   return active,groups
  def plane_bound(ps,caps,active,groups):
   # Actual tail words at distinct prefixes sharing a coordinate are
   # pairwise distinct, so total in each plane is bounded by union size.
   b=sum(caps[j] for j in active)
   for ax in range(3):
    x=0
    for group in groups[3*ax:3*ax+3]:
     m=0;s=0
     for j in group:
      m|=ps[j];s+=caps[j]
     x+=min(s,m.bit_count())
    b=min(b,x)
   return b
  far=[sum(1<<j for j in range(27) if dist[i][j]==3) for i in range(27)]
  @functools.lru_cache(200000)
  def tailcap(m):
   if not m:return 0
   ans=1
   for i in bits(m):
    q=m&far[i]
    if q:ans=2
    for j in bits(q):
     if q&far[j]:return 3
   return ans
  def reverse_bound(ps,active):
   masks=[0]*81
   for j in active:
    p=1<<left[j]
    for v in bits(ps[j]):masks[v]|=p
   return sum(map(tailcap,masks))
  @functools.lru_cache(None)
  def extend6(m):
   a=F
   for i in bits(m):a&=A3[i]
   return a
  def exact_extra(Ps,chosen,fixed_assign):
   global passes,timeout,singleton_witness
   cand=[];group=[]
   for j,p in enumerate(left):
    pool=Ps[j] if p not in singles else Ps[j]&extend6(chosen[j])
    for x in bits(pool):cand.append((p,x));group.append(p)
   n=len(cand)
   if n<34:return
   G=[0]*27;A=[0]*n
   for i,p in enumerate(group):G[p]|=1<<i
   limits=[2 if p in singles else 5 for p in range(27)];cnt=[0]*27
   for i,(p,x) in enumerate(cand):
    A[i]=sum(1<<j for j,(q,y) in enumerate(cand) if i!=j and dist[p][q]+taildist[x][y]>=3)
   nodes=[0]
   def dfs(P,chosen_ids):
    nodes[0]+=1
    if nodes[0]%1024==0 and time.monotonic()-case_start>180:timeout=True;return None
    need=34-len(chosen_ids)
    if need<=0:return chosen_ids[:]
    if P.bit_count()<need or sum(min((P&g).bit_count(),limits[i]-cnt[i]) for i,g in enumerate(G))<need:return None
    order=[];colors=[];U=P;c=0
    while U:
     c+=1;avail=U
     while avail:
      b=avail&-avail;v=b.bit_length()-1;U-=b;avail&=U&~A[v]
      order.append(v);colors.append(c)
    for v,c in zip(reversed(order),reversed(colors)):
     if c<need:return None
     b=1<<v
     if not P&b:continue
     p=group[v];cnt[p]+=1;L=P&A[v]
     if cnt[p]==limits[p]:L&=~G[p]
     z=dfs(L,chosen_ids+[v]);cnt[p]-=1
     if z is not None:return z
     if timeout:return None
     P&=~b
    return None
   z=dfs((1<<n)-1,[])
   if z is not None:
    high=[(p,x) for i,C in enumerate(Cs) for j,p in enumerate(C) for x in bits(fixed_assign[i][j%3])]
    high += [(left[j],x) for j,m in chosen.items() for x in bits(m)]
    code=high+[cand[i] for i in z]
    assert len(code)==100 and len(set(code))==100
    assert all(dist[p][q]+taildist[x][y]>=3 for (p,x),(q,y) in I.combinations(code,2))
    passes+=1;singleton_witness=code
    json.dump(code,open("/tmp/a373-full6-exact-residual-answer.json","w"))
    print("FOUND VERIFIED 100 WORD CODE",flush=True)
  def single_dfs(Ps,remain,saved,chosen,fixed_assign,stab,saved_by_pos):
   global snodes,passes,timeout,singleton_witness
   snodes+=1
   if snodes%1000==0 and time.monotonic()-case_start>180:timeout=True;return
   # Once selected, an isolated six-subset's actual cell size is bounded
   # by 6 plus its d3-compatible extension cap (clipped to 8).
   active,groups=active_for(tuple(sorted(remain)))
   raw={j:min(Ps[j].bit_count(),maxc[j]) for j in active}
   if any(raw[j]<6 for j in remain):return
   if marginal_bound(Ps,raw,groups,saved_by_pos)<100:return
   U={j:cap(Ps[j],maxc[j]) for j in active}
   if any(U[j]<6 for j in remain):return
   ub=marginal_bound(Ps,U,groups,saved_by_pos,use_hall=True)
   if ub<100:return
   if base+saved+reverse_bound(Ps,active)<100:return
   if not remain:
    exact_extra(Ps,chosen,fixed_assign);return
   dom={i:six_candidates(Ps[i]) for i in remain};i=min(remain,key=lambda j:len(dom[j]))
   if not dom[i]:return
   p=left[i];rest=remain-{i}
   seen=set()
   for x in dom[i]:
    if len(stab)>1:
     if x in seen:continue
     seen.update(image(x,g) for g in stab)
     newstab=tuple(g for g in stab if image(x,g)==x)
    else:newstab=stab
    ext=cap(Ps[i]&extend6(x),2)
    ss=saved+6+ext
    vv=[]
    for j,q in enumerate(left):
     z=Ps[j];e=dist[p][q]
     if e==1:z&=allowed1(x)
     elif e==2:z&=~x
     vv.append(z)
    single_dfs(tuple(vv),rest,ss,chosen|{i:x},fixed_assign,newstab,saved_by_pos|{i:6+ext})
    if timeout:return
  def dfs(todo,ps,fixed_assign):
   global survivors,maxraw,maxexact,nodes,timeout
   nodes+=1
   if nodes%1000==0 and time.monotonic()-case_start>180:timeout=True;return
   u=[min(x.bit_count(),c) for x,c in zip(ps,maxc)]
   if any(v<6 for j,v in zip(left,u) if j in singles):return
   raw=sum(u)
   if raw<threshold:return
   if not todo:
    maxraw=max(maxraw,raw)
    v=[cap(x,c) for x,c in zip(ps,maxc)]
    if any(x<6 for j,x in zip(left,v) if j in singles):return
    mx=sum(v);maxexact=max(maxexact,mx)
    if mx>=threshold:
     survivors+=1
     single_dfs(ps,{j for j,p in enumerate(left) if p in singles},0,{},fixed_assign,tuple(g for g in root_stab if all(imtuple(v,g)==v for v in fixed_assign.values())),{})
    return
   i=min(todo,key=lambda i:todo[i].bit_count());L=todo[i];others={j:m for j,m in todo.items() if j!=i}
   while L and not timeout:
    b=L&-L;L-=b;a=b.bit_length()-1;nexts={j:m&supports(i,a,j) for j,m in others.items()}
    if all(nexts.values()):dfs(nexts,tuple(x&y for x,y in zip(ps,Ps[i][a])),fixed_assign|{i:Ds[i][a]})
  cases=[]
  start=int(sys.argv[3]) if len(sys.argv)>3 else 0
  stop=int(sys.argv[4]) if len(sys.argv)>4 else len(Ds[1])
  for z in range(start,min(stop,len(Ds[1]))):
   x=Ds[1][z];case_start=time.monotonic();timeout=False
   before=(nodes,snodes,passes)
   dfs({},tuple(a&b for a,b in zip(Ps[0][0],Ps[1][z])),{0:root,1:x})
   case=dict(index=z,timeout=timeout,nodes=nodes-before[0],singleton_nodes=snodes-before[1],passes=passes-before[2],seconds=round(time.monotonic()-case_start,3))
   cases.append(case);print("CASE",case,flush=True)
   json.dump(cases,open(sys.argv[2]+".partial","w"),indent=2)
   if passes:break
  timeout=any(c["timeout"] for c in cases) or start!=0 or stop<len(Ds[1])
 print("residual result",m,"surviving nontrivial gluing",survivors,"nodes",nodes,"max raw among nonpruned leaves",maxraw,"max exact",maxexact,"singleton nodes",snodes,"remaining full gluing capacity passes",passes,"timeout",timeout,"seconds",round(time.monotonic()-t,3),flush=True)
 results.append(dict(mask=m,survivors=survivors,timeout=timeout,nodes=nodes,threshold=threshold,maxraw=maxraw,maxexact=maxexact,singleton_nodes=snodes,full_passes=passes))
json.dump(results,open(sys.argv[2],"w"),indent=2)
