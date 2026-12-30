"""Allow low-weight newly uncovered vertices when re-covering a global
dual: repair them using additional exact singleton clique rows with
total cost below the remaining gap. Greedy clique grouping can only
improve repair cost, still exact, no numerical LP.
Any individual deficit >= gap MUST be covered by selected core."""
import sys,json,itertools as I,time
from pathlib import Path
from global_unrestricted_anticode_conditional_dual import K,blocked,bits,N,ALL
F=json.load(open(sys.argv[1]));maxr=int(sys.argv[3]);cap=int(sys.argv[4]);out=[]
for j,r in enumerate(F):
 S=r['words'][:];D=sum(1<<w for w in r['deficient']);t0=time.monotonic();nodes=0;cells=0
 scale=r['scale'];cover=[0]*N
 for R,v in r['dual']:
  for w in R:cover[w]+=v
 cost=r['upper'];gap=100*scale-cost;d=[max(0,scale-v) for v in cover]
 H=sum(1<<v for v in bits(D) if d[v]>=gap)
 def repair(D):
  # Partition all uncovered deficient words into conflict cliques.
  # Sorted by deficit so each clique weight is its max required amount.
  G=[]
  for v in sorted(bits(D),key=lambda v:-d[v]):
   for R,w in G:
    if all(K[v]>>u&1 for u in R):R.append(v);break
   else:G.append(([v],d[v]))
  if sum(w for R,w in G)<gap:return G
  return None
 def rec(D,A,t):
  global nodes
  nodes+=1
  M=D&H
  if not M:
   R=repair(D)
   if R is not None:return [],R
   if not t:return None
   # With no mandatory high deficit left, search optional blockers of
   # any remaining deficits. A useful addition must cover at least one.
   P=0
   for v in bits(D):P|=K[v]
   P&=A
  else:
   if not t:return None
   if t==1:
    P=A
    for v in bits(M):
     P&=K[v]
     if not P:return None
   else:
    P=0;few=N+1
    for v in bits(M):
     p=K[v]&A;s=p.bit_count()
     if not s:return None
     if s<few:few=s;P=p
  for v in sorted(bits(P),key=lambda v:sum(d[w] for w in bits(D&K[v])),reverse=True):
   A&=~(1<<v)
   z=rec(D&~K[v],A&~K[v],t-1)
   if z is not None:return [v]+z[0],z[1]
  return None
 for k in range(1,maxr+1):
  found=False;SB=sum(1<<w for w in S)
  for U in I.combinations(S,k):
   if time.monotonic()-t0>cap:break
   Q=[w for w in S if w not in U];B=blocked(Q);D1=D&~B;cells+=1
   z=rec(D1,ALL&~(B|SB),k-1)
   if z is None:continue
   V,RR=z;T=Q+V;newrows=r['dual']+RR
   cost2=r['upper']+sum(v for R,v in RR)
   cc=cover[:]
   for R,v in RR:
    for w in R:cc[w]+=v
   DD=[i for i,v in enumerate(cc) if v<scale]
   assert len(T)<len(S) and cost2<100*scale and not(sum(1<<v for v in DD)&~blocked(T))
   q=dict(r);q.update(words=T,dual=newrows,upper=cost2,deficient=DD)
   out.append(q);print('IMPROVE',j,len(S),'->',len(T),'r',k,'repair rows',len(RR),'cost',cost2/scale,'sec',time.monotonic()-t0,flush=True);found=True;break
  if found or time.monotonic()-t0>cap:break
 print('END',j,'mandatory',H.bit_count(),'all',D.bit_count(),'gap',gap,'cells',cells,'nodes',nodes,'found',found,'sec',time.monotonic()-t0,flush=True)
 Path(sys.argv[2]).write_text(json.dumps(out))
