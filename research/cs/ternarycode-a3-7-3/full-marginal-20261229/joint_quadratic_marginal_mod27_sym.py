"""Exact necessary profile constraints from centered quadratic Fourier norm residues.
Each six-support torus independently minimizes over all sign choices and unknown graph edges.
All costs are integer, no numerical optimizer. This is a relaxation, not a sufficient test.
"""
from itertools import combinations_with_replacement,combinations
from pathlib import Path
from collections import defaultdict
import numpy as np,sys
path=Path('../scratch-cache');table=np.full((3**15,3),255,np.uint8);powers=[3**(14-i) for i in range(15)]
for l in (path/'quadratic-torus-cost.txt').read_text().splitlines():
 m,*w=map(int,l.split());code=sum(powers[i] for i in range(15) if m>>i&1);table[code]=w
Z=table.reshape((3,)*15+(3,))
for i in range(15):
 def sl(v):return (slice(None),)*i+(v,)
 Z[sl(2)]=np.minimum(Z[sl(0)],Z[sl(1)])
T=[]
for k in range(4):
 t=defaultdict(set)
 for l in (path/f'pair-marginal-zerozero-{k}.txt').read_text().splitlines():
  a,b,r,g,f,z=map(int,l.split());t[a,b].add((r,g,f,z))
 T.append(t)
edges=list(combinations(range(7),2));tri=list(combinations(range(7),3));subedges=[[j for j,(a,b) in enumerate(edges) if i not in (a,b)] for i in range(7)]
edgeindex={e:i for i,e in enumerate(edges)}
triedge=[[edgeindex[i,j] for i,j in combinations(T,2)] for T in tri]
inc=[[t for t,g in enumerate(triedge) if j in g] for j in range(21)]
def exact(p,R,f2,f6,tt):
 modular=(f6<78 and R<15)
 opts=[]
 for i,j in edges:
  m={}
  for r,g,f,z in tt[p[i],p[j]]:
   if f6<78 and g:continue
   if not modular:z=0
   m[g,f,z]=min(m.get((g,f,z),999),r)
  opts.append([(r,g,f,z) for (g,f,z),r in m.items()])
 if any(not o for o in opts):return None,0
 fs=[min(f for r,g,f,z in o) for o in opts];rs=[min(r for r,g,f,z in o) for o in opts];gs=[next(iter(g)) if len(g:={v[1] for v in o})==1 else 2 for o in opts]
 order=sorted(range(21),key=lambda j:(len(opts[j]),-(max(f for r,g,f,z in opts[j])-fs[j])))
 maxf=[max(f for r,g,f,z in o) for o in opts];rem=[0]*22
 for i in range(20,-1,-1):j=order[i];rem[i]=rem[i+1]+maxf[j]-fs[j]
 trsum=[sum(p[i] for i in T)+sum(fs[j] for j in ee) for T,ee in zip(tri,triedge)]
 assigned=[None]*21;nodes=0;s=sum(p)
 # Equal single-moment coordinates may be ordered lexicographically
 # by their already earlier incidences; greedy selection among tied
 # vertices gives such a representative of every permutation orbit.
 symmetry=[[(edgeindex[k,i],edgeindex[k,i+1]) for k in range(i)] for i in range(1,6) if p[i]==p[i+1]]
 def canonical():
  for checks in symmetry:
   for a,b in checks:
    x,y=assigned[a],assigned[b]
    if x is None or y is None:break
    if x>y:return False
    if x<y:break
  return True
 nzero={21: 28, 14: 36, 9: 34, 8: 30, 6: 31, 4: 35, 5: 36, 2: 33, 1: 32, 0: 34}
 target=[];zr=[0]*7;forbid=False
 if modular:
  for i in range(7):
   x=sum(nzero[a] for j,a in enumerate(p) if j!=i)-12
   if x%3:forbid=True
   target.append((x//3)%3)
 if forbid:return None,0
 links=[[] for _ in range(21)]
 for o,ee in enumerate(subedges):
  for k,j in enumerate(ee):links[j].append((o,powers[k]))
 residues=[(-s+a)%3 for a in p];qidx=[sum(powers[k]*gs[j] for k,j in enumerate(ee)) for ee in subedges]
 # suffix possible pair zero-zero sum residues, separate each omission.
 suffix=[[1]*7 for _ in range(22)]
 for k in range(20,-1,-1):
  j=order[k];a,b=edges[j]
  for i in range(7):
   u=suffix[k+1][i]
   suffix[k][i]=u if i in (a,b) else __import__('functools').reduce(lambda m,z:m|(((u<<z)|(u>>(3-z)))&7),{o[3] for o in opts[j]},0)

 def dfs(i,total):
  nonlocal nodes
  nodes+=1
  if total>f2 or total+rem[i]<f2:return False
  if not canonical():return False
  if modular and any(not (suffix[i][j]>>((target[j]-zr[j])%3)&1) for j in range(7)):return False
  if 5*sum(rs)>3*R:return False
  rr=sum(max(0,(trsum[t]-13)//9,*(rs[j] for j in ee)) for t,ee in enumerate(triedge))
  if rr>R:return False
  qmin=sum(int(table[qidx[o],residues[o]]) for o in range(7))
  if qmin>f6:return False
  if i==21:
   if f6<96 and len({a%3 for a in p})==1 and not any(gs) and f6 not in (0,72,81,90):return False
   return True
  j=order[i];oldf,oldr,oldg=fs[j],rs[j],gs[j]
  for r,g,f,z in sorted(opts[j],key=lambda x:(x[2],x[0],x[1])):
   delta=f-oldf;fs[j]=f;rs[j]=r;gs[j]=g;assigned[j]=(r,g,f,z)
   for t in inc[j]:trsum[t]+=delta
   for k,w in links[j]:
    qidx[k]+=(g-oldg)*w
    if modular:zr[k]+=z
   if dfs(i+1,total+delta):return True
   for t in inc[j]:trsum[t]-=delta
   for k,w in links[j]:
    qidx[k]-=(g-oldg)*w
    if modular:zr[k]-=z
  fs[j]=oldf;rs[j]=oldr;gs[j]=oldg;assigned[j]=None
  return False
 yes=dfs(0,sum(fs));return assigned.copy() if yes else None,nodes
for e in map(int,sys.argv[1:] or ['772']):
 G=405*e-311430
 for R in range(min(19,G//108)+1):
  if R//5>=len(T):continue
  tt=T[R//5];A=sorted({x for a,b in tt for x in (a,b)})
  if R<15:A=[x for x in A if x in (0,1,2,4,5,6,8,9,14,21)]
  fmin={k:min(f for r,g,f,z in v) for k,v in tt.items()};rmin={k:min(r for r,g,f,z in v) for k,v in tt.items()};gmin={k:next(iter(GG)) if len(GG:={g for r,g,f,z in v})==1 else 2 for k,v in tt.items()}
  F1hi=(735+9*R)//15;F1lo=max(0,(735+9*R-(G-108*R)//3+14)//15)
  before=after=exact_after=nodes=0;profiles=set();best=9999;ex=None
  for p in combinations_with_replacement(A,7):
   s=sum(p)
   if not F1lo<=s<=F1hi:continue
   pp=list(combinations(p,2))
   if any(k not in fmin for k in pp):continue
   lo=sum(fmin[k] for k in pp);hi=(735+9*R-15*s)//5
   if lo>hi or 5*sum(rmin[k] for k in pp)>3*R:continue
   rt=sum(max(rmin[a,b],rmin[a,c],rmin[b,c],0,(a+b+c+fmin[a,b]+fmin[a,c]+fmin[b,c]-21+8)//9) for a,b,c in combinations(p,3))
   if rt>R:continue
   gs=[gmin[k] for k in pp];qmin=sum(int(table[sum(powers[j]*gs[k] for j,k in enumerate(subedges[i])),(-s+p[i])%3]) for i in range(7));best=min(best,qmin)
   for f2 in range(lo,hi+1):
    f3=735+9*R-15*s-5*f2;rem=G-15*f2-8*f3-108*R
    if rem<0 or rem%5:continue
    f6=rem//5;before+=1
    if f6<qmin or (f6<78 and f6 not in (0,72)):continue
    if f6<78 and (len({a%3 for a in p})!=1 or any(not any(g==0 for r,g,f,z in tt[k]) for k in pp)):continue
    # Fourier F6 sum of 224 conjugate charges; mod3 always zero.
    if f6%3:continue
    if p==(5,)*7 and f2==42 and (R in (1,2) or (R==0 and f6<294) or (R<5 and f6<96)):continue
    after+=1;ans,n=exact(p,R,f2,f6,tt);nodes+=n
    if ans is None:continue
    exact_after+=1;profiles.add(p)
    print("PAIR SURVIVOR",e,R,p,f2,f3,f6,ans,flush=True)
    if ex is None:ex=(p,f2,f3,f6,qmin)
  print('E3',e,'R',R,'before',before,'after',after,'exact after',exact_after,'nodes',nodes,'profiles',len(profiles),'min Q cost',best,'example',ex,flush=True)
