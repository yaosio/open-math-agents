"""Four-five geometry filter using clean one-five and two-five size34 sections.
Valid after complete 34 catalogues and proof that no q2 size35 exists.
Ignore q>=3 high sections; relaxation remains necessary."""
import sys,json,itertools
from collections import defaultdict,Counter
G=json.load(open(sys.argv[1]));clean_edges=defaultdict(set);two_edges=defaultdict(set);dirty_edges=defaultdict(set)
for l in open(sys.argv[2]):
 if l.startswith('edge '):
  _,a,b,f,g,c,e,n=l.split();clean_edges[tuple(map(int,(f,g,c,e)))].add((int(a),int(b)))
for l in open(sys.argv[3]):
 if l.startswith('edge '):
  a,b,*z,n=map(int,l.split()[1:]);assert len(z)==7;two_edges[tuple(z)].add((a,b))
for l in open(sys.argv[4]):
 if l.startswith('edge '):
  a,b,*z,n=map(int,l.split()[1:]);assert len(z)==7;dirty_edges[tuple(z)].add((a,b))
def kind(a):return 1 if a<92 else 2 if a<1944 else 3
def category(m):
 q=(m&15).bit_count()
 if q==1 and not(m&16):return 1
 if q==2:return 3 if m&16 else 2
 return 4
def perms(R,k):
 if k==1:return [tuple(R)]
 if k==2:return list(itertools.permutations(R))
 return [(R[0],R[1],R[2]),(R[1],R[0],R[2])]
def dsig(A,B,i,j,ka,kb):
 out=[]
 for x in perms(A,ka):
  for y in perms(B,kb):
   rows=x+y;col=[canoncol([r.get(h) for r in rows]) for h in range(7)]
   out.append(tuple([col[i],col[j]]+sorted(col[h] for h in range(7) if h not in (i,j))))
 return min(out)
def canoncol(vals):
 d={};s=0
 for x in vals:s=5*s+(0 if x is None else d.setdefault(x,len(d)+1))
 return s
def signature(A,B,i,j):
 out=[]
 for x in itertools.permutations(A):
  for y in itertools.permutations(B):
   rows=x+y;col=[canoncol([r.get(h) for r in rows]) for h in range(7)]
   out.append(tuple([col[i],col[j]]+sorted(col[h] for h in range(7) if h not in (i,j))))
 return min(out)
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
sur=[];hist=Counter();assignments=0;pair_reject=0;clique_reject=0
for ex,A in G:
 leaves=[i for i,(t,m) in enumerate(A) if category(m)<=3]
 owner={i:[h for h in range(5) if A[i][1]>>h&1] for i in leaves}
 possible=False
 for H in marks(ex,A):
  assignments+=1;C={}
  for i,j in itertools.combinations(leaves,2):
   X=[H[h] for h in owner[i]];Y=[H[h] for h in owner[j]]
   if category(A[i][1])==3 or category(A[j][1])==3:
    ki,kj=category(A[i][1]),category(A[j][1]);V={(a,b) for a,b in dirty_edges[dsig(X,Y,i,j,ki,kj)] if kind(a)==ki and kind(b)==kj}
   elif len(X)==2 or len(Y)==2:
    V=two_edges[signature(X,Y,i,j)]
    # The integer signature includes number of rows through leading zeros;
    # explicitly restrict kind because signatures could collide.
    V={(a,b) for a,b in V if (a>=92)==(len(X)==2) and (b>=92)==(len(Y)==2)}
   else:
    X,Y=X[0],Y[0];f=0 if j not in X else (1 if X[j]==0 else 2);g=0 if i not in Y else (1 if Y[i]==0 else 2)
    S=(X.keys()&Y.keys())-{i,j};V=clean_edges[(f,g,len(S),sum(X[h]==Y[h] for h in S))]
   if not V:break
   C[i,j]=V;C[j,i]={(b,a) for a,b in V}
  else:
   domains={i:set.intersection(*[{a for a,b in C[i,j]} for j in leaves if j!=i]) for i in leaves}
   def rec(U,A):
    if not U:return True
    i=min(U,key=lambda i:len(domains[i]))
    for a in domains[i]:
     if all((a,b) in C[i,j] for j,b in A.items()):
      A[i]=a
      if rec(U-{i},A):return True
      del A[i]
    return False
   if rec(set(leaves),{}):possible=True;break
   clique_reject+=1;continue
  pair_reject+=1
 if possible:sur.append((ex,A));hist[(len(leaves),sum(len(owner[i])==1 for i in leaves))]+=1
print('COMPLETE' if '--complete' in sys.argv else 'PARTIAL CATALOG ONLY', 'geometries',len(G),'survivors',len(sur),'label assignments',assignments,'pair rejects',pair_reject,'clique rejects',clique_reject)
for key,n in sorted(hist.items()):print('hist',*key,n)
json.dump(sur,open(sys.argv[5],'w'))
