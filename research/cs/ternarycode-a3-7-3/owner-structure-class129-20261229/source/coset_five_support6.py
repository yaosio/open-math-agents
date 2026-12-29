"""Restricted support-six plane cap: use exact optimal zero-sum5 catalog.
Brouwer-Hämäläinen-Östergård-Sloane Lemma5.2(ii): max11 unique up to
coordinates and affine translation. If no 11-code fits each shortened
slice, plane free-label cap30. A 100-code with plane90 would have 3
sections of30 and 10 outliers; prior exact same-label 4-outlier exclusion
allows at most3 per free symbol, contradiction. Therefore <=89.
"""
from itertools import product,permutations,combinations
from coset_five_normalization import P,base,sub
import json
C={(0,)*5}
for w in [(0,1,2,2,1),(0,2,1,1,2)]:
 for j in range(5):C.add(w[j:]+w[:j])
assert len(C)==11 and all(sum(w)%3==0 for w in C)
assert all(sum(a!=b for a,b in zip(u,v))>=3 for u,v in combinations(C,2))
forms={tuple(sorted(tuple(w[i] for i in p) for w in C)) for p in permutations(range(5))};assert len(forms)==6
Z=[{frozenset(tuple((x+y)%3 for x,y in zip(w,t)) for w in A) for A in forms for t in product(range(3),repeat=5) if sum(t)%3==s} for s in range(3)]
assert list(map(len,Z))==[486]*3
W=[w for w in product(range(3),repeat=6) if sum(w)%3==0]
def dot(a,b):return sum(x*y for x,y in zip(a,b))%3
def cap(T,s,v,c):
 ins=[i for i,u in enumerate(T) if dot(v,u)==c]
 if len(ins)!=4:return None
 H=[P[i] for i in s];H=[tuple((dot(v,w) or 1)*x%3 for x in w) for w in H]
 free=[i for i,w in enumerate(H) if not dot(v,w)]
 if len(free)!=1:return None
 T0=[sub(T[i],T[ins[0]]) for i in ins];U=set(T0)
 b=H[free[0]];tail=[w for i,w in enumerate(H) if i!=free[0]]
 assert len(tail)==6 and all(dot(v,w)==1 for w in tail)
 maxima=[]
 for f in range(3):
  L=[w for w in W if tuple((sum(w[i]*tail[i][j] for i in range(6))+f*b[j])%3 for j in range(3)) in U]
  assert len(L)==108
  for i in range(6):
   for a in range(3):
    pool={w[:i]+w[i+1:] for w in L if w[i]==a};assert len(pool)==36
    maxima.append(max(len(Q&pool) for Q in Z[-a%3]))
 if max(maxima)<=10:return dict(v=v,c=c,plane=ins,maxim=maxima,cap=89,out=next(i for i in range(5) if i not in ins))
 return None
if __name__=='__main__':
 J=json.load(open('/tmp/a373-coset-five-normalization.json'));out=[]
 for i in [148,149,164,166,167,168]:
  r=J[i];T=base+[tuple(r['type'])];s=tuple(r['s']);z=[]
  for v in P:
   if sum(dot(v,P[j])!=0 for j in s)!=6:continue
   for c in range(3):
    a=cap(T,s,v,c)
    if a:z.append(a)
  assert z;assert all(set(a['maxim'])=={10} for a in z)
  out.append(dict(i=i,proofs=z));print(i,'all54 cap10, free slice<=30, plane<=89',flush=True)
 json.dump(out,open('/tmp/a373-coset-five-support6.json','w'))
