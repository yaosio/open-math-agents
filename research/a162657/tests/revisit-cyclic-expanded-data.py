"""Neutral binary descendants, financed by the binary numerator.
Disjoint high layers exclude all bounded roots using their order lower bound.
"""
from pathlib import Path
exec((Path(__file__).parent/'revisit-amplifier-data.py').read_text().split('rows=list(csv.DictReader')[0])
def key(r):return tuple(int(r[k]) for k in ('p','q','k','l'))
prior={key(r) for r in csv.DictReader(open('revisit-high-carry-repair-coverage.csv')) if r['parity_extension']=='True'}
for f in ('neutral-forest-data','alternate-base-data','amplifier-data','universal-layer-coverage','pooled-layer-data','binary-descendant-data','cyclic-binary-data'):
 prior|={key(r) for r in csv.DictReader(open('revisit-'+f+'.csv'))}
P2=P
P=list(map(int,primerange(3,1000001)))
@lru_cache(None)
def binaryroots(L):
 return frozenset(r for r in P2 if pow(2,L%(r-1),r)==1)
def try_source(p,q,a,b,fp,e):
 B=b+1;K=v(B,p);D=B//p**K
 useLayers=p%q not in (1,q-1) and pow(q,D,p)==1
 R=closure(q,p,roots(q,B,p),0)
 C=sum(v(r+1,p) for r in R);Z=credit(q,B,2)+sum(v(r+1,2) for r in R)
 for L in range(2,Z+K+201):
  if credit(2,L,q):continue
  T=closure(q,p,binaryroots(L),0)-R
  M=max(R|T,default=1);I=0
  while p**(I+1)<=M-1:I+=1
  E=max(0,K-I) if useLayers else 0
  if L-1>Z+E+sum(v(t+1,2) for t in T):continue
  J=C+credit(2,L,p)
  # Take a prefix of target-charged descendants (including full
  # collection) with backward funding preserved. Roots + descendant
  # closure may traverse R; such paths do not double count any prime.
  # Full T paid by binary numerator and sigma(R) or sigma(T).
  # For every t, incoming from some root or previous ancestor suffices.
  for t in sorted(T):
   if L-1<=Z+E+v(t+1,2) and (1<<L)-1>=t and ((1<<L)-1)%t==0 and (a+fp+J+v(t+1,p)+1)%e:
    return I,E,L,C,Z,sorted(R),[t]
  J+=sum(v(t+1,p) for t in T)
  if (a+fp+J+1)%e:return I,E,L,C,Z,sorted(R),sorted(T)
 return None
out=[]
for r in csv.DictReader(open('revisit-high-carry-data.csv')):
 if key(r) in prior:continue
 p,q,d,e,k,l,a,b,fp,gq=map(int,[r[x] for x in ('p','q','d','e','k','l','a','b','initial_p_credit','initial_q_credit')])
 A=try_source(p,q,a,b,fp,e);B=try_source(q,p,b,a,gq,d)
 if A or B:
  H=A or B;out.append((p,q,k,l,'q->p' if A else 'p->q',*H[:5],';'.join(map(str,H[5])),';'.join(map(str,H[6]))))
print('expanded source-root positives',len(out),'remaining',2380-len(prior)-len(out))
with open('revisit-cyclic-expanded-data.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','k','l','direction','offset','extra_layers','binary_length','forest_credit','forest_budget','forest','descendants']);w.writerows(out)
