"""Global support-five hyperplane hole bound for any hypothetical 100-code.
Puncture two free coordinates: projection injective. For an outlier tail,
five nearest in-plane tails admit only four distinct legal erased prefixes,
so some in-plane tail is vacant. One hole meets at most five outliers of
one residue, at most nine total across both (their prefixes must be distinct).
Thus n_r+5*n_c<=405 for r!=c and (100-n_c)+9*n_c<=729 => n_c<=78;
if only one outside residue is possible then n_c<=76.
"""
from coset_five_subsupport import *
def hole_constraints(T,s):
 R=set(strong_constraints(T,s))
 for v in P:
  support=sum(sum(a*b for a,b in zip(v,P[i]))%3!=0 for i in s)
  if support!=5:continue
  rows=[tuple(int(sum(a*b for a,b in zip(v,u))%3==c) for u in T) for c in range(3)]
  for c in range(3):
   others=[r for r in range(3) if r!=c and any(rows[r])]
   R.add((rows[c],76 if len(others)==1 else 78))
   for r in others:R.add((tuple(5*a+b for a,b in zip(rows[c],rows[r])),405))
 from coset_five_fullstar_hall import cuts
 for p in cuts(T,s):R.add((tuple(int(j!=p['out']) for j in range(5)),100-p['hole_lower']))
 return sorted(R)
def counts_holes(T,s):
 R=hole_constraints(T,s)
 lo=np.array([max([1]+[100-cap for row,cap in R if all(x in (0,1) for x in row) and sum(row)==4 and not row[j]]) for j in range(5)],dtype=np.int64)
 M=100-int(lo.sum())
 if M<0:return np.empty((0,5),np.int64),lo
 if M not in COMPS:
  import itertools
  it=combinations(range(M+4),4);D=[]
  while True:
   l=list(itertools.islice(it,100000))
   if not l:break
   Z=np.diff(np.column_stack([np.full(len(l),-1),np.array(l,dtype=np.int64),np.full(len(l),M+4)]),axis=1)-1
   D.append(Z.astype(np.uint8))
  COMPS[M]=np.concatenate(D)
 C=COMPS[M]+lo.astype(np.uint8);ok=np.all(C<=81,axis=1)
 for row,cap in R:
  if all(x in (0,1) for x in row) and sum(row)==4:continue
  if all(x in (0,1) for x in row) and sum(row)==5:
   if cap<100:ok[:]=False
   continue
  ids=[j for j in range(5) if row[j]]
  if ids:ok&=(C[:,ids].astype(np.int16)*np.array([row[j] for j in ids],dtype=np.int16)).sum(axis=1)<=cap
 return C[ok].astype(np.int64),lo
if __name__=='__main__':
 J=json.load(open('/tmp/a373-coset-five-normalization.json'))
 for i in [146,129,190]:
  r=J[i];T=base+[tuple(r['type'])];s=tuple(r['s']);C,lo=counts_holes(T,s);print(i,'hole lower',lo.tolist(),'counts',len(C))
