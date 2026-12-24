"""Estimate actual root-live graph savings under chronological substitutions."""
import gzip,json,sys,collections
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
replace={}
for f in sys.argv[1:]:
 for row in open(f):
  a=row.split()
  if a[:2]==['hit','target']:
   assert a[4]=='source';replace[tuple(map(int,a[2:4]))]=tuple(map(int,a[5:7]))
def refs(x):
 if isinstance(x,list):
  if len(x)==3 and x[0]=='node':yield tuple(x[1:])
  else:
   for a in x:
    if isinstance(a,list):yield from refs(a)
G={};group={};order={}
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ=='root':root=tuple(obj)
 elif typ=='node':
  s,i,r=obj;key=(s,i);order[key]=len(order);rule=r['rule'];G[key]=set(refs(rule));group[key]=len(rule[1])if rule[0]=='grouped'else 0
assert all(order[s]<order[t]for t,s in replace.items())
todo=[root];seen=set();used=0
while todo:
 x=todo.pop()
 if x in seen:continue
 seen.add(x)
 if x in replace:used+=1;todo.append(replace[x])
 else:todo.extend(G[x])
print('substitutions',len(replace),'used',used,'original',len(G),sum(group.values()),'live',len(seen),sum(group[x]for x in seen if x not in replace),'nodes saved',len(G)-len(seen),'groups saved',sum(group.values())-sum(group[x]for x in seen if x not in replace))
