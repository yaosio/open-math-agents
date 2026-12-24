"""Combine finite paid root forests with guaranteed disjoint high p-adic layers."""
# Reuse exact definitions without running the prior script's top-level search.
from pathlib import Path
exec((Path(__file__).parent/'revisit-amplifier-data.py').read_text().split('rows=list(csv.DictReader')[0])
def key(r):return tuple(int(r[k]) for k in ('p','q','k','l'))
prior={key(r) for r in csv.DictReader(open('revisit-high-carry-repair-coverage.csv')) if r['parity_extension']=='True'}
for f in ('neutral-forest-data','alternate-base-data','amplifier-data','universal-layer-coverage'):
 prior|={key(r) for r in csv.DictReader(open('revisit-'+f+'.csv'))}
def try_pool(p,q,a,b,fp,e):
 B=b+1;K=v(B,p);D=B//p**K
 if p%q in (1,q-1) or pow(q,D,p)!=1:return None
 R=closure(q,p,roots(q,B,p),0)
 M=max(R,default=1);I=0
 while p**(I+1)<=M-1:I+=1
 extra=max(0,K-I)
 C=sum(v(r+1,p) for r in R);Z=credit(q,B,2)+sum(v(r+1,2) for r in R)+extra
 for L in range(1,Z+2):
  if credit(2,L,q):continue
  if (a+fp+C+credit(2,L,p)+1)%e:return I,extra,L,C,Z,sorted(R)
 return None
out=[]
for r in csv.DictReader(open('revisit-high-carry-data.csv')):
 if key(r) in prior:continue
 p,q,d,e,k,l,a,b,fp,gq=map(int,[r[x] for x in ('p','q','d','e','k','l','a','b','initial_p_credit','initial_q_credit')])
 A=try_pool(p,q,a,b,fp,e);B=try_pool(q,p,b,a,gq,d)
 if A or B:
  H=A or B
  out.append((p,q,k,l,'q->p' if A else 'p->q',*H[:5],';'.join(map(str,H[5]))))
print('pooled positives',len(out),'remaining',2380-len(prior)-len(out))
with open('revisit-pooled-layer-data.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','k','l','direction','offset','extra_layers','binary_length','receiver_credit','budget','forest']);w.writerows(out)
