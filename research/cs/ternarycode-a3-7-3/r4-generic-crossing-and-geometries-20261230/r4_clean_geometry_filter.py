"""Complete necessary descriptor relaxation for R=4 four/three five cells.
One high mark chosen on each of six nonexceptional axes; marks normalized 0.
No assumptions on projection labels beyond literal equalities.
"""
import sys,itertools
from collections import Counter,defaultdict
k=int(sys.argv[1]);assert k in (3,4)
edges=defaultdict(set)
for line in open(sys.argv[2]):
 if line.startswith('edge '):
  _,a,b,f,g,c,e,n=line.split()
  edges[tuple(map(int,(f,g,c,e)))].add((int(a),int(b)))
P=list(itertools.permutations(range(k)))
pm=[[sum(1<<p[i] for i in range(k) if m>>i&1) for m in range(1<<k)] for p in P]
descs=[(t,m) for t in range(1,1<<k) for m in range(1,1<<k) if m&t==m]
seen=set()
def gen(A,at,cap):
 if len(A)==6:
  if any(c>1 for c in cap):return
  ex=sum(1<<i for i,c in enumerate(cap) if c)
  # Reject duplicate fully matched literal triples, unless exceptional mark
  # could differentiate them.
  col=[tuple(i for i,(t,m) in enumerate(A) if t>>h&1) for h in range(k)]
  for h,j in itertools.combinations(range(k),2):
   if ex>>h&1 or ex>>j&1:continue
   if col[h]==col[j] and all(A[i][1]>>h&1 and A[i][1]>>j&1 for i in col[h]):return
  g=min((p[ex],tuple(sorted((p[t],p[m]) for t,m in A))) for p in pm)
  seen.add(g);return
 for i in range(at,len(descs)):
  t,m=descs[i]
  if any((t>>j&1)>cap[j] for j in range(k)):continue
  c=tuple(cap[j]-(t>>j&1) for j in range(k));r=5-len(A)
  if any(x>r+1 for x in c) or sum(c)<r or sum(c)>k*r+k:continue
  gen(A+[(t,m)],i,c)
gen([],0,(3,)*k)
print('raw geometries',len(seen),flush=True)
def marks(ex,A):
 # All symbol assignments modulo per-axis interchange of 1 and 2.
 rowopts=[]
 for t,m in A:
  unmatched=[h for h in range(k) if (t&~m)>>h&1]
  opts=[]
  for signs in itertools.product((1,2),repeat=max(0,len(unmatched)-1)):
   z={h:0 for h in range(k) if m>>h&1}
   z.update(zip(unmatched,(1,)+signs));opts.append(z)
  rowopts.append(opts)
 exceptional=[h for h in range(k) if ex>>h&1]
 exopts=[]
 def add(v):
  if len(v)==len(exceptional):exopts.append(dict(zip(exceptional,v)));return
  for a in range(min(2,max(v,default=-1)+1)+1):add(v+[a])
 add([])
 for rows in itertools.product(*rowopts,exopts):
  H=tuple({i:r[h] for i,r in enumerate(rows) if h in r} for h in range(k))
  if len({tuple(sorted(x.items())) for x in H})==k:yield H
def compatible(H,clean,owner):
 C={}
 for i,j in itertools.combinations(clean,2):
  X,Y=H[owner[i]],H[owner[j]]
  f=0 if j not in X else (1 if X[j]==0 else 2)
  g=0 if i not in Y else (1 if Y[i]==0 else 2)
  S=(X.keys()&Y.keys())-{i,j}
  z=(f,g,len(S),sum(X[h]==Y[h] for h in S))
  if z not in edges:return False
  C[i,j]=edges[z]
 def rec(at,A):
  if at==len(clean):return True
  i=clean[at]
  opts=set.intersection(*[{b for a,b in C[j,i] if a==A[j]} for j in clean[:at]]) if at else set(range(92))
  for x in opts:
   A[i]=x
   if rec(at+1,A):return True
  return False
 return rec(0,{})
old=0;new=0;hist=Counter();sur=[]
for ex,A in sorted(seen):
 leaves=[i for i,(t,m) in enumerate(A) if m.bit_count()==1]
 owner={i:A[i][1].bit_length()-1 for i in leaves}
 possible=[]
 for l in range(min(len(leaves),3)+1) if k==3 else (0,):
  for dirty in itertools.combinations(leaves,l):
   clean=tuple(i for i in leaves if i not in dirty)
   if len(set(owner[i] for i in clean))!=len(clean):continue
   if l==3 and any(all(A[i][1]>>h&1 for i in dirty) for h in range(k)):continue
   # Old triangle rule: pairwise exact one physical shared marked axis,
   # both normalized high symbol. Exceptional marks not used here.
   possible.append(clean)
 if not possible:continue
 old+=1
 ok=False
 for H in marks(ex,A):
  for clean in possible:
   if compatible(H,clean,owner):ok=True;break
  if ok:break
 if ok:
  new+=1;hist[(len(leaves),ex.bit_count())]+=1;sur.append((ex,A))
print('same-special survivors',old,'full graph survivors',new,flush=True)
for t,n in sorted(hist.items()):print('hist',*t,n)
import json
json.dump(sur,open(sys.argv[3],'w'))
