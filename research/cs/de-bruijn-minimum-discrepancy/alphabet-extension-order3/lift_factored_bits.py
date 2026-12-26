"""Factored exact order-three alphabet extension SAT.
For k>=7 it covers ALL cyclic Euler tours which preserve the old
Euler-tour edge order: every excursion of new edges has <=3 Xs,
and each gap between Xs has <=2 old symbols. No excursion catalogue
is materialized. Only the central-X and old-pair-X labels need explicit
exact-cover constraints, because at each vertex closed-excursion flow
balances the other new-edge labels. See README for proof.
"""
import sys,json,time,itertools
from collections import defaultdict
from lift_order3 import check,z3solve
from lift_general_excursions import CNF2
def gen(E,gaplimit=4,puresym=-1,which='all'):
 w=[a for a,b,c in E]
 k=max(w)+1;K=k+1;N=len(w);X=k
 assert len(E)==k**3 and len(set(map(tuple,E)))==len(E)
 starts=[tuple(E[(i-1)%N][1:])for i in range(N)]
 targets=[tuple(E[i][:2])for i in range(N)]
 F=CNF2();pairs=[p for p in itertools.combinations(range(K),2)if which=="all" or (which=="new")==(X in p)];M=len(pairs)
 D=[[[F.var()for _ in range(2)]for p in pairs]for i in range(N)]
 labels=defaultdict(list);read=[];act=[];pure=[]
 def land(*xs):
  if len(xs)==1:return xs[0]
  v=F.var();F.add(v,*(-x for x in xs))
  for x in xs:F.add(-v,x)
  return v
 def gap(enabled):
  v1=[F.var()for _ in range(k+1)];v2=[F.var()for _ in range(k+1)]
  F.one(v1);F.one(v2)
  # index k is null. No second symbol without first, no symbols
  # without the following X.
  F.add(-v1[k],v2[k]);F.add(enabled,v1[k])
  return v1,v2
 def ends(G,enabled):
  l,r=G
  # If X is active, predecessor is last old gap letter, or X.
  P=[[]for _ in range(K)]
  for a in range(k):P[a]=[r[a],land(l[a],r[k])]
  P[X]=[land(enabled,l[k])]
  # turn OR of mutually exclusive cases into indicator
  out=[]
  for vs in P:
   if len(vs)==1:out.append(vs[0]);continue
   v=F.var();F.add(-v,*vs)
   for x in vs:F.add(-x,v)
   out.append(v)
  return out
 def nexts(g,enabled,following,a):
  # X followed by gap-first, following X, or a return to old vertex.
  l,r=g;out=l[:k]+[land(following,l[k])]
  end=land(enabled,-following)
  v=F.var();F.add(-v,out[a],end);F.add(-out[a],v);F.add(-end,v);out[a]=v
  return out
 def emit(cur,choices):
  # Each difference offset is a two-bit integer 0..3.
  # Only slots that can affect a pair allocate a new state.
  mandatory=next((a for a,v in choices.items()if v is None),None)
  out=[]
  for m,(a,b) in enumerate(pairs):
   old=cur[m];p=choices.get(a,0);q=choices.get(b,0)
   if p==q==0:out.append(old);continue
   h,l=old;H,L=F.var(),F.var();out.append([H,L])
   def inc(pre):
    # no overflow; low toggles; high becomes OR.
    F.add(*pre,-h,-l);F.add(*pre,l,L);F.add(*pre,-l,-L)
    F.add(*pre,-h,H);F.add(*pre,-l,H);F.add(*pre,h,l,-H)
   def dec(pre):
    # no underflow; low toggles; high becomes AND.
    F.add(*pre,h,l);F.add(*pre,l,L);F.add(*pre,-l,-L)
    F.add(*pre,h,-H);F.add(*pre,l,-H);F.add(*pre,-h,-l,H)
   if mandatory is not None:
    if mandatory==a:inc([])
    else:assert mandatory==b;dec([])
    continue
   if p:inc([-p])
   if q:dec([-q])
   pre=[x for x in (p,q)if x]
   for u,v in ((h,H),(l,L)):
    F.add(*pre,-u,v);F.add(*pre,u,-v)
  return out
 for i,c in enumerate(w):
  a,b=starts[i];assert c==targets[i][0]
  A,B,C=[F.var()for _ in range(3)];act.append(A)
  F.add(-B,A);F.add(-C,B)
  if starts[i]!=targets[i]:F.add(A)
  G1=gap(B);G2=gap(C)
  allslots=G1+G2
  # Optional deliberate restriction on total gap length.
  if gaplimit<4:
   for ss in itertools.combinations(allslots,gaplimit+1):
    F.add(*(S[k]for S in ss))
  read.append((a,b,c,A,B,C,G1,G2))
  # Required old-pair-X labels, one per base or length-two internal gap.
  labels[a,b,X].append(A)
  for G in (G1,G2):
   l,r=G
   for u,v in itertools.product(range(k),repeat=2):labels[u,v,X].append(land(l[u],r[v]))
  # All central-X labels, including XXX.
  n1=nexts(G1,A,B,c)
  for t,v in enumerate(n1):labels[b,X,t].append(v)
  p2=ends(G1,B);n2=nexts(G2,B,C,c)
  for u,v in itertools.product(range(K),repeat=2):labels[u,X,v].append(land(p2[u],n2[v]))
  p3=ends(G2,C)
  for t,v in enumerate(p3):labels[t,X,c].append(v)
  P=land(C,G1[0][k],G2[0][k]);pure.append(P)
  if puresym>=0 and (a!=puresym or b!=puresym):F.add(-P)
  # Propagate prefix potentials through the at most ten emitted slots.
  cur=D[i]
  for choices in [{a:A},{b:A},{X:A},{t:G1[0][t]for t in range(k)},{t:G1[1][t]for t in range(k)},{X:B},{t:G2[0][t]for t in range(k)},{t:G2[1][t]for t in range(k)},{X:C},{c:None}]:
   cur=emit(cur,choices)
  end=D[(i+1)%N]
  for vs,ws in zip(cur,end):
   for v,z in zip(vs,ws):F.add(-v,z);F.add(v,-z)
 for lab in itertools.product(range(K),repeat=3):
  a,b,c=lab
  if b==X or (a!=X and b!=X and c==X):F.one(labels[lab])
 # Pure-run gap exclusion (requires all old letters).
 purecuts=0
 for i,p in enumerate(pure):
  seen=set()
  for d in range(1,N):
   j=(i+d)%N;seen.add(w[(j-1)%N])
   if len(seen|set(starts[j]))==k:break
   F.add(-p,-act[j]);purecuts+=1
  seen=set(starts[i])
  for d in range(1,N):
   j=(i-d)%N;seen.add(w[j])
   if len(seen)==k:break
   F.add(-p,-act[j]);purecuts+=1
 print('factored label constraints',len(labels),'pure cuts',purecuts,flush=True)
 return F,read
def go(path,lim,ms,puresym,which='all',cuts=None):
 w=json.load(open(path));k=max(w)+1;assert check(w,k)==3
 N=len(w);E=[tuple(w[(i+j)%N]for j in range(3))for i in range(N)]
 if cuts is not None:
  i,j,l=cuts;assert 0<=i<j<l<=N
  E=E[:i]+E[j:l]+E[i:j]+E[l:]
 print('breaks in old edge order',sum(a[1:]!=b[:2]for a,b in zip(E,E[1:]+E[:1])),'pair constraints',which,'cuts',cuts,flush=True)
 t=time.monotonic();F,R=gen(E,lim,puresym,which)
 watch=[x for a,b,c,A,B,C,G1,G2 in R for x in [A,B,C]+G1[0]+G1[1]+G2[0]+G2[1]]
 print(path,'limit',lim,'pure symbol',puresym,'vars',F.n,'clauses',len(F.cl),'build',round(time.monotonic()-t,3),flush=True)
 r,M=z3solve(F,watch,ms)
 print('result',r,'total',round(time.monotonic()-t,3),flush=True)
 if r==1:
  u=[]
  for a,b,c,A,B,C,G1,G2 in R:
   if A in M:u.extend((a,b,k))
   for flag,G in ((B,G1),(C,G2)):
    if flag in M:
     for S in G:
      q=next(t for t,x in enumerate(S)if x in M)
      if q!=k:u.append(q)
     u.append(k)
   u.append(c)
  width=check(u,k+1)
  if which=="all":assert width<=3
  out=f'factored-break-{k}-to-{k+1}-gap{lim}-{which}-pure{puresym}.json';json.dump(u,open(out,'w'));print('verified',len(u),width,out,flush=True)
if __name__=='__main__':go(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5],None if len(sys.argv)<7 else tuple(map(int,sys.argv[6].split(','))))
