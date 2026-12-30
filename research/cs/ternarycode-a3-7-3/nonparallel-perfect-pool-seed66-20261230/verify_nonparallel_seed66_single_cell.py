"""Independent exact proof of seed66 one-cell expansion bound 99.
This is a restricted family only, not an upper bound for A_3(7,3).
Input seed file is the stored switched99 catalog (first line count).
"""
from itertools import product,combinations
from functools import lru_cache
from collections import Counter
from pathlib import Path
import time,sys
P=list(product(range(3),repeat=3));V=list(product(range(3),repeat=4));W=list(product(range(3),repeat=7));I={v:i for i,v in enumerate(V)};hd=lambda x,y:sum(a!=b for a,b in zip(x,y));A4=[sum(1<<j for j,u in enumerate(V) if hd(v,u)>=3) for v in V]
def bits(x):
 while x:b=x&-x;x^=b;yield b.bit_length()-1
def cliques(A,m,k,s=0):
 if k==0:yield s;return
 while m.bit_count()>=k:
  b=m&-m;m^=b;j=b.bit_length()-1;yield from cliques(A,m&A[j],k-1,s|b)
Q=set()
for z in cliques(A4,A4[0],8,1):
 for v in V:Q.add(sum(1<<I[tuple((a+b)%3 for a,b in zip(V[i],v))] for i in bits(z)))
assert len(Q)==72
row=list(map(int,Path(__file__).with_name('seed66-original-indexed.txt').read_text().strip().split()));assert len(row)==99
seed=[tuple(W[i][j] for j in (3,4,5,0,1,2,6)) for i in row];assert len(set(seed))==99 and all(hd(x,y)>=3 for x,y in combinations(seed,2))
Z=[]
for p in P:
 s=sum(1<<I[w[3:]] for w in seed if w[:3]==p);q=[q for q in Q if q&s==s];assert len(q) in (1,2);u=0
 for z in q:u|=z
 Z += [p+V[i] for i in bits(u)]
assert len(set(Z))==369 and set(seed)<=set(Z);S=set(Z);add=lambda x,y:tuple((a+b)%3 for a,b in zip(x,y));trans=[t for t in W if add(Z[0],t) in S and all(add(x,t) in S for x in Z)]
assert len(trans)==9;print('base translations',trans,flush=True);assert any(t[:3]==(1,1,1) for t in trans)
T=(0,0,0,1,2,1,0);assert T in trans and add(add(T,T),T)==(0,)*7
parts=list(combinations(range(7),2));priority=[(3,5),(4,5),(0,2),(0,5),(2,5),(3,4)]
def run(p,plain=False):
 E=Z if plain else Z+[p+v for v in V if p+v not in S];N=len(E);B=(1<<len(Z))-1;ALL=(1<<N)-1;OUT=ALL^B;A=[sum(1<<j for j,y in enumerate(E) if hd(x,y)>=3) for x in E];ix={x:i for i,x in enumerate(E)};tr=[ix[add(x,T)] for x in E];assert len(set(tr))==N and all((i<len(Z))==(j<len(Z)) for i,j in enumerate(tr));
 def translate(s):return sum(1<<tr[i] for i in bits(s))
 def canon(s):return s==min(s,translate(s),translate(translate(s)))
 @lru_cache(None)
 def cap(mask):
  best=0
  def go(P,n):
   nonlocal best
   best=max(best,n);x=P;c=0;L=[]
   while x:
    q=x;c+=1
    while q:
     b=q&-q;i=b.bit_length()-1;x^=b;q&=x&~A[i];L.append((i,c))
   for i,c in reversed(L):
    if n+c<=best:return
    go(P&A[i],n+1);P^=1<<i
  go(mask,0);return best
 M={ij:[sum(1<<k for k,x in enumerate(E) if (x[ij[0]],x[ij[1]])==(a,b)) for a,b in product(range(3),repeat=2)] for ij in parts}
 caps={ij:[cap(m) for m in M[ij]] for ij in parts};ranked=sorted(parts,key=lambda ij:sum(caps[ij]));ub=sum(caps[ranked[0]]);print('prefix',p,'size',N,'best partition',ranked[0],ub,'caps',caps[ranked[0]],flush=True)
 if ub<100:return
 assert not plain
 if p!=(0,1,1):
  ij=min((ij for ij in parts if set(ij)<={0,1,2}),key=lambda ij:sum(caps[ij]));j=3*p[ij[0]]+p[ij[1]];k=100-(sum(caps[ij])-caps[ij][j]);m=M[ij][j];assert k>0;print('modified slice',ij,j,'anchor size',k,flush=True);total=0;live=0
  for z in cliques(A,m,k):
   if not canon(z):continue
   total+=1;alive=ALL
   for i in bits(z):alive&=A[i]
   # Anchor is fixed, so all remaining points must be compatible with it.
   if all(k+sum(cap(alive&x) for x in M[ij2])>=100 for ij2 in [ij]+[q for q in ranked if q!=ij]):live+=1;print('unresolved anchor',p,live,flush=True)
  print('modified exact anchors',total,'survive',live,flush=True);assert not live;return
 # More difficult p011: outside-only anchored search and saturation.
 M6={ij:[m&B for m in M[ij]] for ij in priority};saved=[];nodes=0;literal=Counter();orbit=Counter()
 def go(P0,alive,S0,n):
  nonlocal nodes
  nodes+=1
  if n:
   future=cap(P0);cs=[];b=10**9
   for ij in priority:
    c=[cap(alive&m) for m in M6[ij]];cs.append(c);b=min(b,sum(c))
    if n+future+b<100:return
   if n+b>=100:
    literal[n]+=1
    if canon(S0):saved.append((b+n,n,S0,alive,cs));orbit[n]+=1
  while P0:
   z=P0&-P0;j=z.bit_length()-1;P0^=z;go(P0&A[j],alive&A[j],S0|z,n+1)
 go(OUT,B,0,0);print('outside nodes',nodes,'literal',literal,'orbits',orbit,flush=True);assert sum(literal.values())==2439 and len(saved)==817
 # Fixed-target clique generator uses coloring bound to avoid large failed enumeration.
 def domain(P0,target):
  out=[];stop=False
  def visit(P,n,S):
   nonlocal stop
   if stop:return
   if n==target:
    out.append(S)
    if len(out)>20000:stop=True
    return
   x=P;c=0;L=[]
   while x:
    q=x;c+=1
    while q:
     b=q&-q;j=b.bit_length()-1;x^=b;q&=x&~A[j];L.append((j,c))
   for i,c in reversed(L):
    if n+c<target:return
    visit(P&A[i],n+1,S|(1<<i));P^=1<<i
    if stop:return
  visit(P0,0,0);return None if stop else out
 tests=0;rejections=Counter()
 for ncase,(bound,n,S0,alive,cs) in enumerate(sorted(saved),1):
  opts=[]
  for j,ij in enumerate(priority):
   slack=sum(cs[j])+n-100
   if not 0<=slack<=2:continue
   dom=[]
   for m,k in zip(M6[ij],cs[j]):
    if k:
     d=domain(alive&m,k)
     if d is not None:dom.append(d)
   if len(dom)>=slack+1:
    dom.sort(key=len);opts.append((sum(map(len,dom[:slack+1])),j,dom[:slack+1]))
  assert opts;_,j,D=min(opts,key=lambda z:(z[0],z[1]))
  for d in D:
   for z in d:
    tests+=1;k=z.bit_count();a=alive
    for i in bits(z):a&=A[i]
    for jj in [j]+[x for x in range(6) if x!=j]:
     if n+k+sum(cap(a&m) for m in M6[priority[jj]])<100:rejections[jj]+=1;break
    else:raise AssertionError(('unresolved',ncase,tests))
  if ncase%100==0:print('anchor orbit cases',ncase,'tests',tests,flush=True)
 print('P011 exact closure',len(saved),'tests',tests,'reject',rejections,flush=True)
if len(sys.argv)>1 and sys.argv[1]=='p011':run((0,1,1))
else:
 run((0,0,0),True)
 for b,c in product(range(3),repeat=2):run((0,b,c))
 print('COMPLETE exact seed66 and all single-cell arbitrary expansion families upper99')
