"""Exact local re-cover of a globally certified dual's deficient set.
Unlike restricted parent set cover, replacement words may come from all
2187 ambient points. Remove r fixed words and cover remaining deficits
with <=r-1 mutually compatible replacements. Proof is same integer dual.
Search exhausts radius r for one core unless explicit cap. No global
minimum-size claim if no improvement."""
import sys,json,itertools as I,time
from pathlib import Path
from global_unrestricted_anticode_conditional_dual import K,blocked,bits,N,ALL
F=json.load(open(sys.argv[1]));maxr=int(sys.argv[3]);cap=int(sys.argv[4]);out=[]
for j,r in enumerate(F):
 S=r['words'][:];D=sum(1<<w for w in r['deficient']);t0=time.monotonic();nodes=0;cells=0;last=1
 def rec(D,A,t):
  global nodes
  nodes+=1
  if not D:return []
  if not t:return None
  if t==1:
   for d in bits(D):
    A&=K[d]
    if not A:return None
   return [next(bits(A))]
  # Every newly uncovered point must be blocked by some replacement.
  # Branch on the point with the fewest compatible available blockers.
  P=0;few=N+1
  for d in bits(D):
   q=A&K[d];s=q.bit_count()
   if s==0:return None
   if s<few:few=s;P=q
  for v in sorted(bits(P),key=lambda v:(D&K[v]).bit_count(),reverse=True):
   A&=~(1<<v)
   B=rec(D&~K[v],A&~K[v],t-1)
   if B is not None:return [v]+B
  return None
 while True:
  found=False;old=len(S);SB=sum(1<<w for w in S)
  for k in range(2,maxr+1):
   last=k
   for U in I.combinations(S,k):
    if time.monotonic()-t0>cap:break
    Q=[w for w in S if w not in U];B=blocked(Q);D1=D&~B;cells+=1
    V=rec(D1,ALL&~(B|SB),k-1)
    if V is None:continue
    S=Q+V;assert len(S)<old and not(D&~blocked(S));found=True;print('IMPROVE',j,old,'->',len(S),'r',k,'nodes',nodes,'cells',cells,'sec',time.monotonic()-t0,flush=True);break
   if found or time.monotonic()-t0>cap:break
  if not found:break
 print('END',j,'old',len(r['words']),'new',len(S),'last',last,'cells',cells,'nodes',nodes,'capped',time.monotonic()-t0>cap,'sec',time.monotonic()-t0,flush=True)
 q=dict(r);q['words']=S;out.append(q);Path(sys.argv[2]).write_text(json.dumps(out))
