"""Independent exact B owner→physical reduction using full clean1, clean2, dirty1
crossing graphs. Other selected section types are ignored (necessary relaxation)."""
import sys,itertools,json
from collections import defaultdict,Counter
def kind(a):return 3 if a>=2092 else 2 if a>=92 else 1
def highn(k):return 2 if k==2 else 1
def rown(k):return 2 if k in (2,3) else 1
E=defaultdict(set);O=defaultdict(set)
def insert(a,b,sig):
 ka,kb=kind(a),kind(b);sig=tuple(sig);E[ka,kb,sig].add((a,b))
 r=rown(ka)+rown(kb);rows=[[] for _ in range(r)]
 for c in sig:
  z=[]
  for _ in range(r):z.append(c%5);c//=5
  assert c==0
  for i,x in enumerate(z[::-1]):rows[i].append(x)
 shared=sum(rows[i]==rows[j] for i in range(highn(ka)) for j in range(rown(ka),rown(ka)+highn(kb)))
 O[ka,kb,shared].add((a,b))
def enc(col):
 z=0
 for v in col:z=5*z+v+1
 return z
for fn in sys.argv[1:3]:
 for l in open(fn):
  if l.startswith('edge '):
   a,b,*s,n=map(int,l.split()[1:]);insert(a,b,s)
for l in open(sys.argv[3]):
 if l.startswith('edge '):
  _,a,b,z,n=l.split();a,b=int(a),int(b);a=a-92+2092 if a>=92 else a;b=b-92+2092 if b>=92 else b
  insert(a,b,[enc(v) for v in json.loads(z)])
for l in open(sys.argv[4]):
 if l.startswith('edge '):
  a,b,*s,n=map(int,l.split()[1:]);insert(a,b,s)
# For dirty1 vs clean2 we have only dirty-first literal signature. Use
# dirty-first orientation, reversing endpoints on demand. Coarse overlap symmetric.
for (ka,kb,n),V in list(O.items()):
 O[kb,ka,n].update((b,a) for a,b in V)
def category(m):q=(m&15).bit_count();low=bool(m&16);return (3 if low and q==1 else q if not low and q<=2 else 4)
P=[p+(4,) for p in itertools.permutations(range(4))]
pm=[[sum(1<<p[i] for i in range(5) if m>>i&1) for m in range(32)] for p in P]
def csp(K,C):
 if len(K)<=1:return True
 domains={i:set.intersection(*[{a for a,b in C[i,j]} for j in K if j!=i]) for i in K}
 def rec(U,A):
  if not U:return True
  i=min(U,key=lambda i:len(domains[i]))
  for a in domains[i]:
   if all((a,b) in C[i,j] for j,b in A.items()):
    A[i]=a
    if rec(U-{i},A):return True
    del A[i]
  return False
 return rec(set(K),{})
seen=set()
def gen(A,at,cap):
 if len(A)==6:
  t=min(tuple(sorted(p[m] for m in A)) for p in pm);seen.add(t);return
 for m in range(at,32):
  if not(m&15):continue
  if any((m>>j&1)>cap[j] for j in range(5)):continue
  rem=5-len(A);c=tuple(cap[j]-(m>>j&1) for j in range(5))
  if sum(c)<rem:continue
  gen(A+[m],m,c)
gen([],1,(3,)*5);print('owner orbits',len(seen),flush=True)
keep=[]
for M in sorted(seen):
 K=[i for i,m in enumerate(M) if category(m)!=4]
 C={}
 for i,j in itertools.combinations(K,2):
  x,y=M[i],M[j];v=O[category(x),category(y),((x&15)&(y&15)).bit_count()]
  if not v:break
  C[i,j]=v;C[j,i]={(b,a) for a,b in v}
 else:
  if csp(K,C):keep.append(M)
print('owner CSP survivors',len(keep),flush=True)
G=set()
for M in keep:
 matched=[[i for i,m in enumerate(M) if m>>h&1] for h in range(5)]
 opts=[list(itertools.combinations([i for i in range(7) if i not in S],3-len(S))) for S in matched]
 for extra in itertools.product(*opts):
  T=[0]*7
  for h,(S,X) in enumerate(zip(matched,extra)):
   for i in S+list(X):T[i]|=1<<h
  A=tuple((T[i],M[i]) for i in range(6));ex=T[6]
  G.add(min((p[ex],tuple(sorted((p[t],p[m]) for t,m in A))) for p in pm))
print('physical descriptors',len(G),flush=True)
def marks(ex,A):
 rowopts=[]
 for t,m in A:
  unmatched=[h for h in range(5) if (t&~m)>>h&1];opts=[]
  for signs in itertools.product((1,2),repeat=max(0,len(unmatched)-1)):
   z={h:0 for h in range(5) if m>>h&1};z.update(zip(unmatched,(1,)+signs));opts.append(z)
  rowopts.append(opts)
 exceptional=[h for h in range(5) if ex>>h&1];exopts=[]
 def add(v):
  if len(v)==len(exceptional):exopts.append(dict(zip(exceptional,v)));return
  for a in range(min(2,max(v,default=-1)+1)+1):add(v+[a])
 add([])
 for rows in itertools.product(*rowopts,exopts):
  H=tuple({i:r[h] for i,r in enumerate(rows) if h in r} for h in range(5))
  if len({tuple(sorted(x.items())) for x in H})==5:yield H
def canoncol(vals):
 d={};s=0
 for x in vals:s=5*s+(0 if x is None else d.setdefault(x,len(d)+1))
 return s
def sig(X,Y,i,j,kx,ky):
 out=[]
 for A in (itertools.permutations(X) if kx==2 else (tuple(X),)):
  for B in (itertools.permutations(Y) if ky==2 else (tuple(Y),)):
   rows=A+B;col=[canoncol([r.get(h) for r in rows]) for h in range(7)]
   out.append(tuple([col[i],col[j]]+sorted(col[h] for h in range(7) if h not in (i,j))))
 return min(out)
hist=Counter();sur=[];checks=pairbad=cliquebad=0
for ex,A in sorted(G):
 K=[i for i,(t,m) in enumerate(A) if category(m)!=4]
 owner={i:[h for h in range(5) if A[i][1]>>h&1] for i in K}
 found=False
 for H in marks(ex,A):
  checks+=1;C={}
  for i,j in itertools.combinations(K,2):
   ki,kj=category(A[i][1]),category(A[j][1]);X=[H[h] for h in owner[i]];Y=[H[h] for h in owner[j]]
   if ki==2 and kj==3:
    V={(b,a) for a,b in E[kj,ki,sig(Y,X,j,i,kj,ki)]}
   else:V=E[ki,kj,sig(X,Y,i,j,ki,kj)]
   if not V:break
   C[i,j]=V;C[j,i]={(b,a) for a,b in V}
  else:
   if csp(K,C):found=True;break
   cliquebad+=1;continue
  pairbad+=1
 if found:
  sur.append((ex,A));hist[tuple(sum(category(m)==k for _,m in A) for k in (1,2,3))+ (sum((m&15).bit_count()==2 and bool(m&16) for _,m in A),sum((m&15).bit_count()>=3 for _,m in A))]+=1
print('survivors',len(sur),'label assignments',checks,'pair rejects',pairbad,'clique rejects',cliquebad,flush=True)
for k,v in sorted(hist.items()):print('hist',*k,v)
json.dump(sur,open(sys.argv[5],'w'))
