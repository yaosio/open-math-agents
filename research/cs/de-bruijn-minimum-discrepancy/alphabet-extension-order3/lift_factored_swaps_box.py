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
def gen(E,gaplimit=4,puresym=-1,which='all',blocks=[]):
 w=[a for a,b,c in E]
 k=max(w)+1;K=k+1;N=len(w);X=k
 assert len(E)==k**3 and len(set(map(tuple,E)))==len(E)
 
 F=CNF2()
 assign=[[(None,e)]for e in E];swapvars=[]
 for i,j,l in blocks:
  bb=F.var();swapvars.append(bb)
  alt=E[j:l]+E[i:j]
  for r,ee in enumerate(alt):
   assert assign[i+r]==[(None,E[i+r])]
   assign[i+r]=[(-bb,E[i+r]),(bb,ee)]
 def merge(ls):
  if None in ls:return None
  S=set(ls)
  if any(-a in S for a in S):return None
  if len(S)==1:return next(iter(S))
  v=F.var();F.add(-v,*S)
  for x in S:F.add(-x,v)
  return v
 def values(i,extract):
  V=defaultdict(list)
  for lit,t in assign[i]:V[extract(t)].append(lit)
  return {x:merge(ls)for x,ls in V.items()}
 starts=[values((i-1)%N,lambda e:e[1:])for i in range(N)]
 targets=[values(i,lambda e:e[:2])for i in range(N)]
 oldsyms=[values(i,lambda e:e[0])for i in range(N)]
 pairs=[p for p in itertools.combinations(range(K),2)if which=="all" or (which=="new")==(X in p)];M=len(pairs)
 D=[[[F.var()for _ in range(2)]for p in pairs]for i in range(N)]
 # Use the exact old pair box and let each new-old orientation be 1/2.
 # This is a restriction, not a complete extension model.
 cnt=[0]*K;LO={p:0 for p in pairs if X not in p}
 for c in w:
  cnt[c]+=1
  for a,b in LO:LO[a,b]=min(LO[a,b],cnt[a]-cnt[b])
 for m,p in enumerate(pairs):
  h,l=D[0][m]
  if X not in p:
   d=-LO[p];F.add(h if d&2 else -h);F.add(l if d&1 else -l)
  else:
   F.add(h,l);F.add(-h,-l)
 labels=defaultdict(list);read=[];act=[];pure=[]
 def land(*xs):
  xs=tuple(x for x in xs if x is not None)
  if not xs:return None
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
 def nexts(g,enabled,following,ret):
  l,r=g;out={t:[l[t]]for t in range(k)}
  out[X]=[land(following,l[k])]
  end=land(enabled,-following)
  for t,v in ret.items():out[t].append(land(end,v))
  return [merge(out[t])for t in range(K)]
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
 for i in range(N):
  ST=starts[i];TO=targets[i];RET=oldsyms[i]
  A,B,C=[F.var()for _ in range(3)];act.append(A)
  F.add(-B,A);F.add(-C,B)
  for ab,sp in ST.items():
   for cd,tp in TO.items():
    if ab!=cd:F.add(A,*[-p for p in (sp,tp)if p is not None])
  G1=gap(B);G2=gap(C)
  allslots=G1+G2
  # Optional deliberate restriction on total gap length.
  if gaplimit<4:
   for ss in itertools.combinations(allslots,gaplimit+1):
    F.add(*(S[k]for S in ss))
  read.append((ST,RET,A,B,C,G1,G2))
  # Required old-pair-X labels, one per base or length-two internal gap.
  for (a,b),v in ST.items():labels[a,b,X].append(land(A,v))
  for G in (G1,G2):
   l,r=G
   for u,v in itertools.product(range(k),repeat=2):labels[u,v,X].append(land(l[u],r[v]))
  # All central-X labels, including XXX.
  n1=nexts(G1,A,B,RET)
  starts2=values((i-1)%N,lambda e:e[2])
  for b,u in starts2.items():
   for t,v in enumerate(n1):labels[b,X,t].append(land(u,v))
  p2=ends(G1,B);n2=nexts(G2,B,C,RET)
  for u,v in itertools.product(range(K),repeat=2):labels[u,X,v].append(land(p2[u],n2[v]))
  p3=ends(G2,C)
  for c,u in RET.items():
   for t,v in enumerate(p3):labels[t,X,c].append(land(u,v))
  P=land(C,G1[0][k],G2[0][k]);pure.append(P)
  if puresym>=0:
   for ab,v in ST.items():
    if ab!=(puresym,puresym):F.add(-P,*([-v]if v is not None else []))
  # Propagate prefix potentials through the at most ten emitted slots.
  cur=D[i]
  for choices in [{a:land(A,v)for a,v in values((i-1)%N,lambda e:e[1]).items()},{b:land(A,v)for b,v in starts2.items()},{X:A},{t:G1[0][t]for t in range(k)},{t:G1[1][t]for t in range(k)},{X:B},{t:G2[0][t]for t in range(k)},{t:G2[1][t]for t in range(k)},{X:C},RET]:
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
   j=(i+d)%N;seen.update(oldsyms[(j-1)%N])
   if len(seen|{x for p in starts[j] for x in p})==k:break
   F.add(-p,-act[j]);purecuts+=1
  seen={x for p in starts[i]for x in p}
  for d in range(1,N):
   j=(i-d)%N;seen.update(oldsyms[j])
   if len(seen)==k:break
   F.add(-p,-act[j]);purecuts+=1
 print('factored label constraints',len(labels),'pure cuts',purecuts,flush=True)
 return F,read,swapvars
def select_blocks(w,E,limit):
 from collections import Counter
 K=max(w)+1;N=len(w);pairs=list(itertools.combinations(range(K),2))
 h=[0]*K;H=[h[:]]
 for a in w:h[a]+=1;H.append(h[:])
 lo={p:min(h[p[0]]-h[p[1]]for h in H)for p in pairs}
 hi={p:max(h[p[0]]-h[p[1]]for h in H)for p in pairs}
 cand=[]
 for i in range(N-6):
  for r,s in [(1,1),(1,2),(2,1),(2,2),(2,3),(3,2),(3,3)]:
   j=i+r;l=j+s
   if E[i-1][1:]==E[j][:2] or E[l-1][1:]==E[i][:2] or E[j-1][1:]==E[l][:2]:continue
   h=H[i][:]
   alt=w[j:l]+w[i:j]
   for a in alt:
    h[a]+=1
    if any(not lo[p]<=h[p[0]]-h[p[1]]<=hi[p]for p in pairs):break
   else:
    # prioritize longer swaps crossing pure or double-symbol motifs
    score=(sum(E[t][0]==E[t][1] or E[t][1]==E[t][2]for t in range(i,l)),l-i)
    cand.append((i,j,l,score))
 # distribute choices evenly, avoid overlap. Each selected swap preserves
 # the exact old prefix box pointwise, so any combination also does.
 blocks=[]
 for b in range(limit):
  lo0=b*N//limit;hi0=(b+1)*N//limit
  vs=[x for x in cand if lo0<=x[0] and x[2]<=hi0]
  if vs:
   i,j,l,_=max(vs,key=lambda t:t[3]);blocks.append((i,j,l))
 return blocks
def go(path,lim,ms,puresym,which='all',nblocks=12):
 w=json.load(open(path));k=max(w)+1;assert check(w,k)==3
 N=len(w);E=[tuple(w[(i+j)%N]for j in range(3))for i in range(N)]
 blocks=select_blocks(w,E,nblocks)
 print('independent old-box-preserving swaps',blocks, 'orders',2**len(blocks),flush=True)
 t=time.monotonic();F,R,sw=gen(E,lim,puresym,which,blocks)
 watch=[x for st,re,A,B,C,G1,G2 in R for x in [A,B,C]+G1[0]+G1[1]+G2[0]+G2[1]]+sw
 print(path,'limit',lim,'pair constraints',which,'vars',F.n,'clauses',len(F.cl),'build',round(time.monotonic()-t,3),flush=True)
 r,M=z3solve(F,watch,ms)
 print('result',r,'total',round(time.monotonic()-t,3),flush=True)
 if r==1:
  u=[]
  def on(v):return v is None or (v in M if v>0 else -v not in M)
  for st,re,A,B,C,G1,G2 in R:
   a,b=next(ab for ab,v in st.items()if on(v))
   c=next(a for a,v in re.items()if on(v))
   if A in M:u.extend((a,b,k))
   for flag,G in ((B,G1),(C,G2)):
    if flag in M:
     for S in G:
      q=next(t for t,x in enumerate(S)if x in M)
      if q!=k:u.append(q)
     u.append(k)
   u.append(c)
  width=check(u,k+1)
  if which=='all':assert width<=3
  out=f'factored-swaps-{k}-to-{k+1}-{which}.json';json.dump(u,open(out,'w'));print('verified',len(u),width,out,flush=True)
if __name__=='__main__':go(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5],int(sys.argv[6]))
