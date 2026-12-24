"""Analyze low-exponent target-only obstructions by source length, not larger cutoffs."""
import csv,collections
from pathlib import Path
P=Path(__file__).parent
rows=list(csv.DictReader((P/'revisit-target-fixedpoint-exceptions.csv').open()))
def v(n,p):
 t=0
 while n%p==0:n//=p;t+=1
 return t
cnt=collections.Counter();pairs=collections.Counter();profiles=collections.Counter()
for r in rows:
 if r['class']!='none':continue
 p,q,a,b,fp,gq,d,e,C,D=map(int,[r[x] for x in ('p','q','a','b','initial_p_credit','initial_q_credit','gate_q_to_p','gate_p_to_q','offset_q_to_p','offset_p_to_q')])
 # In the one-active failure phase, orient the initially charging row as source.
 if fp==0 and gq>0:p,q,a,b,fp,gq,d,e,C,D=q,p,b,a,gq,fp,e,d,D,C
 if fp==0 or gq>0:cnt['other']+=1;continue
 cnt['one-active']+=1
 cnt['active-source odd length' if (b+1)%2 else 'active-source even length']+=1
 cnt[f'active-source p-valuation {v(b+1,p)}']+=1
 cnt[f'active initial credit {fp}']+=1
 pairs[p,q]+=1;profiles[p,q,b+1]+=1
print('counts',cnt)
print('distinct directed pairs',len(pairs),'distinct source lengths by pair',len(profiles),'max repeated profile',max(profiles.values()))
print('top profiles',profiles.most_common(12))
