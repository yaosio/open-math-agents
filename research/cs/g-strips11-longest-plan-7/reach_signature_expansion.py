"""Reachability lattice expansion around a realizable relation.
A relation R determines maximal saturated guard set B(R); adding a rule
to any representative yields same new relation. Group new relations,
saturate, count canonical graph choices, retain maximal manageable
templates. No global exclusion claim until exact threshold evaluation.
"""
from pathlib import Path
from math import prod
from collections import Counter
import sys,json
import row_family_saturation as r
N=128
def extend(R,u,v):
 if R[u]>>v&1:return
 t=R[v];b=1<<u
 for x in range(N):
  if R[x]&b:R[x]|=t
def add_rule(R,p,e):
 Q=list(R);m=r.T[p]&r.OLD[e]
 while m:
  b=m&-m;u=b.bit_length()-1;m^=b;extend(Q,u,u^(1<<(e//2)))
 return tuple(Q)
def saturate(R):
 G=[];counts=[]
 for e in range(14):
  allowed=sum(1<<u for u in range(N)if r.OLD[e]>>u&1 and R[u]>>(u^(1<<(e//2)))&1)
  G.extend((p,e)for p in range(14)if p!=e and not(r.T[p]&r.OLD[e]&~allowed))
  counts.append(sum(not(x&~allowed)for x in r.opt[e]))
 return tuple(G),prod(counts)
def sccs(R):
 V=set(range(N));out=[]
 while V:
  u=min(V);C={v for v in V if R[u]>>v&1 and R[v]>>u&1};V-=C;out.append(len(C))
 return sorted(out,reverse=True)
def subset(A,B):return all(not(a&~b)for a,b in zip(A,B))
def main(f):
 A=tuple(r.reach(r.read(f)));base,count=saturate(A);groups={}
 for e in range(14):
  for p in range(14):
   if p==e or (p,e)in base:continue
   R=add_rule(A,p,e);assert R!=A
   groups.setdefault(R,[]).append((p,e))
 out=[]
 for R,adds in groups.items():
  G,num=saturate(R);ss=sccs(R);pairs=sum(x.bit_count()for x in R)
  out.append((num,len(G),pairs,ss,adds,G,R))
 out.sort(key=lambda x:(x[0],x[2],x[4]))
 print(f,'base rules',len(base),'base choices',count,'new raw actions',sum(len(x[4])for x in out),'distinct new reach classes',len(out))
 for i,(num,k,p,ss,adds,G,R) in enumerate(out):
  print(i,'choices',num,'rules',k,'reachable pairs',p,'SCC',ss,'adds',adds,'full',p==N*N)
  # Record all non-full expansions; use exact proofs for selected tractable.
  if p<N*N:
   q=Path(f.replace('.rules',f'-reachup-{i:03}.rules'));q.write_text(''.join(f'{p} {e}\n'for p,e in G))
   assert tuple(r.reach(r.read(q)))==R
 # Dominance among manageable classes, for several count budgets.
 for b in (10**18,10**20,10**22,10**24,10**26,10**30):
  keep=[i for i,x in enumerate(out)if x[0]<=b]
  mx=[i for i in keep if not any(i!=j and subset(out[i][-1],out[j][-1])for j in keep)]
  print('budget',b,'classes',len(keep),'maximal',mx)
if __name__=='__main__':
 for f in sys.argv[1:]:main(f)
