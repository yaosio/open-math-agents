"""Optimistic liveness savings from newly closed complete comparison
groups. This does not include the cost of formal numerical interval
checks and is NOT a rewritten proof."""
import json,gzip,time
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
hits={}
for row in open('interval-all-child-full-hits.txt'):
 a=list(map(int,row.split()));sid,id,n,k,b,g,q,o,h=a[:9]
 hits[sid,id]=a[9:9+n],a[9+n:9+2*n]
def refs(x):
 if isinstance(x,list):
  if len(x)==3 and x[0]=='node':yield tuple(x[1:])
  else:
   for a in x:
    if isinstance(a,list):yield from refs(a)
G={};grp={};changed=0;rg=0;t=time.monotonic()
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ=='root':root=tuple(obj)
 elif typ=='node':
  sid,i,r=obj;key=sid,i;rule=r['rule']
  old=len(rule[1])if rule[0]=='grouped'else 0
  if key in hits:
   assert old
   nm,om=hits[key]
   groups=[]
   for g in rule[1]:
    ps=g[-1]
    if all((nm[x]|om[x])>>y&1 for x,y in ps) and any((nm[x]>>y&1)and not(om[x]>>y&1)for x,y in ps):
     continue
    groups.append(g)
   if len(groups)!=old:
    changed+=1;rg+=old-len(groups);rule=['grouped',groups,rule[2]]
    G[key]=set(refs(rule));grp[key]=len(groups);continue
  G[key]=set(refs(rule));grp[key]=old
seen=set();q=[root]
while q:
 x=q.pop()
 if x in seen:continue
 seen.add(x);q.extend(G[x])
print('changed parents',changed,'direct removed groups',rg,'live nodes',len(seen),'live groups',sum(grp[x]for x in seen),'net groups saved',1869806-sum(grp[x]for x in seen),'sec',time.monotonic()-t)
