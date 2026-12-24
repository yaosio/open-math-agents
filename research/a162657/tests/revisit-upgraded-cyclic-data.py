"""Try funded helper-row upgrades before the coupled binary block."""
from pathlib import Path
exec((Path(__file__).parent/'revisit-amplifier-data.py').read_text().split('rows=list(csv.DictReader')[0])
def key(r):return tuple(int(r[k]) for k in ('p','q','k','l'))
prior={key(r) for r in csv.DictReader(open('revisit-high-carry-repair-coverage.csv')) if r['parity_extension']=='True'}
for f in ('neutral-forest-data','alternate-base-data','amplifier-data','universal-layer-coverage','pooled-layer-data','binary-descendant-data','cyclic-binary-data','cyclic-expanded-data'):
 prior|={key(r) for r in csv.DictReader(open('revisit-'+f+'.csv'))}
P2=P
P=list(map(int,primerange(3,1000001)))
@lru_cache(None)
def binaryroots(L):
 return frozenset(r for r in P2 if pow(2,L%(r-1),r)==1)
def try_source(p,q,a,b,fp,e):
 B=b+1;K=v(B,p);D=B//p**K
 if p%q in (1,q-1) or pow(q,D,p)!=1:return None
 R=closure(q,p,roots(q,B,p),0)
 C=sum(v(r+1,p) for r in R);Z=credit(q,B,2)+sum(v(r+1,2) for r in R)
 for s in sorted(R):
  if s>200:continue
  surplus=credit(q,B,s)+sum(v(r+1,s) for r in R)-1
  for d in range(2,surplus+1,2):
   ratio=(s**(d+2)-1)//(s-1)//(s+1)
   if ratio%q==0:continue
   # New roots from the upgraded row are allowed as ordinary paid
   # descendants of the original source bank.
   U=closure(q,p,[r for r in P2 if ratio%r==0],0)-R
   N=R|U
   J=C+v(ratio,p)+sum(v(r+1,p) for r in U)
   W=Z+v(ratio,2)+sum(v(r+1,2) for r in U)
   for L in range(2,W+K+151):
    if credit(2,L,q):continue
    T=closure(q,p,binaryroots(L),0)-N
    M=max(N|T,default=1);I=0
    while p**(I+1)<=M-1:I+=1
    E=max(0,K-I)
    if L-1>W+E+sum(v(t+1,2) for t in T):continue
    Pcredit=J+credit(2,L,p)+sum(v(t+1,p) for t in T)
    if (a+fp+Pcredit+1)%e:return s,d,I,E,L,J,W,sorted(R),sorted(U),sorted(T)
 return None
out=[]
for r in csv.DictReader(open('revisit-high-carry-data.csv')):
 if key(r) in prior:continue
 p,q,d,e,k,l,a,b,fp,gq=map(int,[r[x] for x in ('p','q','d','e','k','l','a','b','initial_p_credit','initial_q_credit')])
 A=try_source(p,q,a,b,fp,e);B=try_source(q,p,b,a,gq,d)
 if A or B:
  H=A or B;out.append((p,q,k,l,'q->p' if A else 'p->q',*H[:7],*(';'.join(map(str,z)) for z in H[7:])))
print('upgraded cyclic positives',len(out),'remaining',2380-len(prior)-len(out))
with open('revisit-upgraded-cyclic-data.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','k','l','direction','upgrade_base','increment','offset','extra_layers','binary_length','forest_credit','forest_budget','forest','upgrade_descendants','binary_descendants']);w.writerows(out)
