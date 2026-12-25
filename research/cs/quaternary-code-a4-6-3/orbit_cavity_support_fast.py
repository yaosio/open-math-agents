from pathlib import Path
from itertools import product,combinations
from collections import defaultdict
import sys,time
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
C=Path(sys.argv[1]).read_text().split();K=int(sys.argv[2]);start=time.monotonic()
bad={x for a,b in combinations(C,2)if D(a,b)<3 for x in(a,b)}
F=sorted(set(C)-bad);FC=set(F);gain=165-len(F)
P=defaultdict(list)
for z in product('0123',repeat=6):
 w=''.join(z)
 if w in FC:continue
 b=sum(1<<j for j,v in enumerate(F)if D(w,v)<3)
 if b.bit_count()<=K:P[b].append(w)
# Exact support hyperedges: every deleted fixed vertex needs two compatible
# selected words in an inclusion-minimal solution. Zero-blocker free words
# cannot provide that support; they are always available in the cavity.
L=defaultdict(list)
for b in P:
 if not b:continue
 for j in range(len(F)):
  if b>>j&1:L[j].append(b)
S=set()
for j,bs in L.items():
 for a,b in combinations(bs,2):
  u=a|b
  if u.bit_count()<=K and any(D(w,v)>=3 for w in P[a]for v in P[b]):S.add(u)
 for a in bs:
  if any(D(w,v)>=3 for w,v in combinations(P[a],2)):S.add(a)
# A successful minimal R equals a union of support masks: choose one
# compatible support pair for each removed fixed vertex. Conversely, only
# necessary; exact independent-packing check still required.
S=sorted(S,key=lambda b:(b.bit_count(),b))
print('fixed',len(F),'free',len(P[0]),'patterns',len(P),'support masks',len(S),'budget',K,flush=True)
W=sum(P.values(),[]);idx={w:i for i,w in enumerate(W)}
# Bitset compatibility graph. Branch-and-bound exact clique with coloring.
A=[0]*len(W)
for i,w in enumerate(W):
 for j,v in enumerate(W[:i]):
  if D(w,v)>=3:A[i]|=1<<j;A[j]|=1<<i
PB={b:sum(1<<idx[w]for w in L)for b,L in P.items()}
def exact(U,t):
 if U.bit_count()<t:return None
 def rec(P,cur):
  if len(cur)>=t:return cur
  if P.bit_count()+len(cur)<t:return None
  order=[];colors=[];rem=P;color=0
  while rem:
   color+=1;q=rem
   while q:
    z=q&-q;i=z.bit_length()-1
    order.append(i);colors.append(color);rem^=z;q&=~(z|A[i])
  for i,c in zip(reversed(order),reversed(colors)):
   if len(cur)+c<t:return None
   w=rec(P&A[i],cur+[i])
   if w is not None:return w
   P&=~(1<<i)
  return None
 return rec(U,[])
a=0
for t in range(1,len(P[0])+1):
 if exact(PB[0],t)is None:break
 a=t
print('free alpha',a,flush=True)
seen={0};Q=[0];cap=200000;checked=pruned=0
for u in Q:
 if len(seen)>cap:print('UNKNOWN capped',len(seen),'checked',checked,flush=True);sys.exit()
 sz=u.bit_count();eligible=0;v=u
 while True:
  eligible|=PB.get(v,0)
  if v==0:break
  v=(v-1)&u
 if a+(eligible&~PB[0]).bit_count()>=gain+sz:
  checked+=1;res=exact(eligible,gain+sz)
  if res is not None:
   ans=[w for j,w in enumerate(F)if not u>>j&1]+[W[i]for i in res]
   assert len(ans)>=165 and all(D(x,y)>=3 for x,y in combinations(ans,2))
   Path('answer-6-3-cavity-support.txt').write_text('\n'.join(ans)+'\n')
   print('FOUND',len(ans));sys.exit()
 else:pruned+=1
 if sz==K:continue
 for s in S:
  v=u|s
  if v!=u and v.bit_count()<=K and v not in seen:seen.add(v);Q.append(v)
print('EXACT',len(Q),'pruned by free alpha capacity',pruned,'clique checks',checked,'seconds',time.monotonic()-start)
