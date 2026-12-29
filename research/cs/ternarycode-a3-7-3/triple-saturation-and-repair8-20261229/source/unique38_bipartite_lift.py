"""Exact projection master for the unique 38-word slice branch.
Other two slices form a 62-set of distinct tails, distance>=2; induced distance2 graph bipartite.
Lazy odd-cycle inequalities certified by direct graph traversal.
"""
from unique38_lift import *
from collections import deque
def model():
 C=CNF(0);X=[C.var() for _ in V];exact(C,binsum(C,X),62)
 D=[[d(a,b) for b in V] for a in V];N=[{j for j in range(len(V)) if D[i][j]==2} for i in range(len(V))]
 for i,j in combinations(range(len(V)),2):
  if D[i][j]==1:C.add(-X[i],-X[j])
 tri=set()
 for i in range(len(V)):
  for j in N[i]:
   for k in N[i]&N[j]:tri.add(tuple(sorted((i,j,k))))
 for q in tri:C.add(*[-X[i] for i in q])
 # Additional shortening capacity of both new slices jointly: when fix k tail coords,
 # total<=2*A3(6-k,3); also count>= if all other fixed-symbol slices bounded.
 for k,cap in ((1,36),(2,18),(3,6)):
  for cc in combinations(range(6),k):
   for q in product(range(3),repeat=k):
    Q=[X[i] for i,w in enumerate(V) if all(w[j]==s for j,s in zip(cc,q))]
    if Q:le(C,binsum(C,Q),cap)
 f=Path('/tmp/a373-unique38-bipartite-master.cnf');C.dump(f);print('candidate tails',len(V),'triangles',len(tri),'vars',C.n,'clauses',len(C.C),flush=True);return f,X,N
def color(S,N):
 color={};par={};depth={}
 for a in S:
  if a in color:continue
  color[a]=0;par[a]=None;depth[a]=0;Q=deque([a])
  while Q:
   i=Q.popleft()
   for j in N[i]&S:
    if j not in color:color[j]=1-color[i];par[j]=i;depth[j]=depth[i]+1;Q.append(j)
    elif color[j]==color[i]:
     a=i;b=j;A=[a];B=[b]
     while depth[a]>depth[b]:a=par[a];A.append(a)
     while depth[b]>depth[a]:b=par[b];B.append(b)
     while a!=b:a=par[a];b=par[b];A.append(a);B.append(b)
     q=A+B[-2::-1];assert len(q)%2==1 and len(q)==len(set(q));assert all(q[(i+1)%len(q)] in N[z] for i,z in enumerate(q));return None,q
 return color,None
if __name__=='__main__':
 lim=int(sys.argv[1]);iters=int(sys.argv[2]);f,X,N=model();dummy=Path('/tmp/a373-projection2-dummy.cnf');sl=f.with_suffix('.slots');sl.write_text(' '.join(map(str,X))+'\n');p=subprocess.Popen(['/tmp/a373-incremental-phase',str(f),str(dummy),str(sl)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
 known=set();t0=time.monotonic()
 for i in range(iters):
  t=time.monotonic();p.stdin.write(f'M {lim}\n');p.stdin.flush();rc,*q=map(int,p.stdout.readline().split())
  if rc!=10:print('master',rc,'iteration',i,'seconds',time.monotonic()-t,flush=True);break
  S={x-2 for x in q};assert len(S)==62;A,cycle=color(S,N)
  if A is not None:
   W100=[(0,)+w for w in W]+[(1+c,)+V[j] for j,c in A.items()]
   assert len(W100)==100 and all(d(a,b)>=3 for a,b in combinations(W100,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W100)+'\n');print('ANSWER verified',flush=True);break
  # Add all witnessed odd cycles from repeatedly removing one cycle vertex (each is valid).
  new=set();q=S.copy()
  while cycle:
   c=tuple(sorted(cycle));new.add(c);q.remove(cycle[0]);_,cycle=color(q,N)
  new-=known;assert new;known|=new;p.stdin.write('ADD '+str(len(new))+'\n'+'\n'.join(' '.join(str(-X[j]) for j in q)+' 0' for q in sorted(new))+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
  print(i,'seconds',round(time.monotonic()-t,3),'new',len(new),'total',len(known),flush=True);json.dump(sorted(known),open('/tmp/a373-unique38-bipartite-cuts.json','w'))
 p.stdin.write('Q\n');p.stdin.flush();p.wait();print('elapsed',time.monotonic()-t0,flush=True)
