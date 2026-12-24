"""Build one source-neutral credit menu per low-carry obstruction profile.
Every target sharing source p,q,B uses the same menu. Negative results are
bounded-search negatives, not mathematical nonexistence."""
from pathlib import Path
exec((Path(__file__).parent/'revisit-amplifier-data.py').read_text().split('rows=list(csv.DictReader')[0])
residual={(int(r['receiver']),int(r['source']),int(r['source_length'])) for r in csv.DictReader(open('revisit-lowcarry-menu-residual.csv'))}
profile=collections.defaultdict(list)
for r in csv.DictReader(open('revisit-target-fixedpoint-exceptions.csv')):
 if r['class']!='none':continue
 p,q,a,b,fp,gq,d,e=map(int,[r[x] for x in ('p','q','a','b','initial_p_credit','initial_q_credit','gate_q_to_p','gate_p_to_q')])
 if fp==0 and gq>0:p,q,a,b,fp,gq,d,e=q,p,b,a,gq,fp,e,d
 if fp==0 or gq>0 or (p,q,b+1) not in residual:continue
 # Reverse: use the initially inactive receiver as a fixed source.
 profile[q,p,a+1].append((b,gq,d))
@lru_cache(None)
def broots(L):return frozenset(r for r in P if pow(2,L%(r-1),r)==1)
counts=collections.Counter();out=[];cert=[]
for (p,q,B),A in profile.items():
 R=closure(q,p,roots(q,B,p),0)
 Z=credit(q,B,2)+sum(v(r+1,2) for r in R)
 C=sum(v(r+1,p) for r in R)
 # Distinct menu residues; for any receiver exponent, choose a quiet residue.
 e=A[0][2];menu={}
 for L in range(1,Z+31):
  if credit(2,L,q):continue
  T=closure(q,p,broots(L),0)-R
  if L-1<=Z:menu.setdefault((C+credit(2,L,p))%e,(L,tuple(sorted(R))))
  if L-1<=Z+sum(v(t+1,2) for t in T):
   menu.setdefault((C+credit(2,L,p)+sum(v(t+1,p) for t in T))%e,(L,tuple(sorted(R|T))))
  for t in broots(L)&T:
   if L-1<=Z+v(t+1,2):
    menu.setdefault((C+credit(2,L,p)+v(t+1,p))%e,(L,tuple(sorted(R|{t}))))
  if len(menu)>1:break
 solved=sum(any((a+fp+m+1)%e for m in menu) for a,fp,e in A)
 for J,(L,H) in menu.items():cert.append((p,q,B,e,J,L,';'.join(map(str,H))))
 counts['targets']+=len(A);counts['solved']+=solved
 counts['profiles_full' if solved==len(A) else 'profiles_partial' if solved else 'profiles_none']+=1
 if solved<len(A):
  F=(q**B-1)//(q-1)
  out.append((p,q,B,len(A),solved,Z,C,len(R),len(menu),';'.join(map(str,sorted(menu))),F))
with open('revisit-lowcarry-reverse-residual.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['receiver','source','source_length','targets','covered','binary_stock','receiver_credit','neutral_root_count','menu_size','menu','source_stock']);w.writerows(out)
print(counts,'remaining',counts['targets']-counts['solved'])
print('residual small lengths',collections.Counter(r[2] for r in out).most_common(12))

with open('revisit-lowcarry-reverse-menu-data-certificates.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['receiver','source','source_length','gate','credit_residue','binary_length','bank']);w.writerows(cert)
