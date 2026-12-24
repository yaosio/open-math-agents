"""Independent exact verification of both directed low-carry menus."""
from pathlib import Path
from functools import lru_cache
exec((Path(__file__).parent/'revisit-verify-bank-data.py').read_text().split("seen=set()")[0])
prime=lru_cache(None)(prime);vg=lru_cache(None)(vg)
menus={}
for name in ('revisit-lowcarry-menu-data-certificates.csv','revisit-lowcarry-reverse-menu-data-certificates.csv'):
 rr=rows(name)
 for r in rr:
  p,q,B,e,J,L=map(int,[r[k] for k in ('receiver','source','source_length','gate','credit_residue','binary_length')])
  H=list(map(int,r['bank'].split(';'))) if r['bank'] else []
  assert p!=q and prime(p) and prime(q) and p>=3 and q>=3
  assert len(H)==len(set(H)) and all(prime(t) and t not in (2,p,q) for t in H)
  assert all((t+1)%q for t in H) and vg(q,2,L)==0
  assert all(vg(t,q,B)+vg(t,2,L)+sum(v(t,s+1) for s in H)>=1 for t in H)
  assert L-1<=vg(2,q,B)+sum(v(2,s+1) for s in H)
  assert (sum(v(p,s+1) for s in H)+vg(p,2,L))%e==J
  menus.setdefault((p,q,B),set()).add(J)
 print(name,len(rr),'verified',flush=True)
count=0;rem=[]
for r in rows('revisit-target-fixedpoint-exceptions.csv'):
 if r['class']!='none':continue
 p,q,a,b=map(int,[r[k] for k in ('p','q','a','b')])
 # Check actual return gate before using modular certificate.
 d,e=int(r['gate_q_to_p']),int(r['gate_p_to_q'])
 fp,gq=vg(p,q,b+1),vg(q,p,a+1)
 ok1=any((a+fp+J+1)%e for J in menus.get((p,q,b+1),[]))
 ok2=any((b+gq+J+1)%d for J in menus.get((q,p,a+1),[]))
 if ok1 or ok2:count+=1
 else:rem.append((p,q,a,b,d,e,fp,gq))
print('covered',count,'remaining',len(rem),'remaining p>=13',sum(r[0]>=13 for r in rem))
with (P/'revisit-lowcarry-exact-residual.csv').open('w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','a','b','d','e','p_credit','q_credit']);w.writerows(rem)
