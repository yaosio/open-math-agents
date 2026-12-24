"""Can a whole parent be covered by a single representative per twin
class and one secondary per non-singleton class? Audit against actual
group-covered query representatives, not merely abstract classes."""
import json,gzip,collections,time
from projection_bound import below,bits
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
direct=set(map(tuple,json.load(open('direct-auto-coverage-keys.json'))));stats=collections.Counter();good={}
def pick(P,groups):
 B=below(P);classes=collections.defaultdict(list)
 for i,c in enumerate(zip(P,B)):classes[c].append(i)
 cid={i:c for c,vs in classes.items()for i in vs}
 used=collections.defaultdict(set);same={}
 for g in groups:
  for x,y in g[-1]:
   if cid[x]==cid[y]:
    same[cid[x]]=(x,y)
   else:used[cid[x]].add(x);used[cid[y]].add(y)
 R=S=0
 for c,vs in classes.items():
  u=used[c]
  if len(u)>1:return None,'multiple'
  if u:r=next(iter(u))
  else:r=same[c][0]if c in same else vs[0]
  R|=1<<r
  if len(vs)>1:
   if c not in same or r not in same[c]:return None,'secondary'
   other=next(x for x in same[c] if x!=r);S|=1<<other
 return (R,S),'ok'
t=time.monotonic()
for mode,obj in stream_items('root-topological-exact-cover.json.gz'):
 if mode!='node':continue
 sid,i,r=obj
 if r['rule'][0]!='grouped' or any(g[2]for g in r['rule'][1]) or (sid,i)in direct:continue
 P=tuple(r['P']);g=r['rule'][1];m,why=pick(P,g)
 stats['parents']+=1;stats['groups']+=len(g);stats[why]+=1;stats[why+' groups']+=len(g)
 if m:good[sid,i]=m
print(stats,'seconds',time.monotonic()-t,flush=True)
json.dump([[s,i,*m]for(s,i),m in good.items()],open('representative-mask-good.json','w'),separators=(',',':'))
