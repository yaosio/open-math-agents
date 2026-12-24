"""Measure whether maximum zero-charge group coverage makes twin
expansion unnecessary. Purely empirical, not a proof."""
import sys,collections,time,json,gzip
from projection_bound import bits,below
s=open('verify_grouped_graph.py').read()
exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')].split('def ')[0] if False else s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
directKeys=[];prior={};count=collections.Counter();hist=collections.Counter();t=time.monotonic()
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 sid,i,r=obj;P=tuple(r['P']);k=r['k'];n=len(P);rule=r['rule'];prior[sid,i]=(P,k)
 if rule[0]!='grouped' or any(g[2]for g in rule[1]):continue
 allmask=(1<<n)-1;B=below(P);need=[allmask^((1<<a)|P[a]|B[a])for a in range(n)];covered=[0]*n
 for D,U,c,rev,f,rr,ps in rule[1]:
  S=allmask^(D|U);R=D|U
  T=prior[tuple(rr[1:])][0] if rr[0]=='node' else tuple(rr[2]);Tn=below(T)
  kept=list(bits(S))
  for a in bits(R):covered[a]=allmask^(1<<a)
  for j,a in enumerate(kept):
   if covered[a]==allmask^(1<<a):continue
   covered[a]|=R
   row=T[f[j]]|Tn[f[j]]
   for q,b in enumerate(kept):
    if row>>f[q]&1:covered[a]|=1<<b
 missing=sum((x&~y).bit_count()for x,y in zip(need,covered))
 if not missing:directKeys.append([sid,i])
 count['direct_groups']+=len(rule[1])*(not missing)
 count['groups']+=len(rule[1])
 count['nodes']+=1;count['direct']+=not missing; count['missing']+=missing
 count['required']+=sum(x.bit_count()for x in need)
 hist[n,not missing]+=1
 if count['nodes']%10000==0:print(count,round(time.monotonic()-t,1),flush=True)
print(count,sorted(hist.items()),round(time.monotonic()-t,1),flush=True)

json.dump(directKeys,open('direct-auto-coverage-keys.json','w'),separators=(',',':'))
