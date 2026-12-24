"""Dependency sizes for three actual opening shapes. A possible split
only if LTS's reviewed statement is expressed as the lower bound."""
import gzip,json,collections
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
deps={};base={};shape={}
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 _,i,r=obj;tag,*w=r['rule'];refs=[]
 if tag=='grouped':refs=[g[5]for g in w[0]]
 elif tag in ('ref','adjacent-median'):refs=[w[0]]
 elif tag=='project':refs=[w[3]]
 elif tag=='opening':refs=[w[1]]
 deps[i]=[x[2]for x in refs if x[0]=='node']
 base[i]=len(refs)
for i in [147157,44656,150359,150361]:
 seen=set();todo=[i]
 while todo:
  a=todo.pop()
  if a in seen:continue
  seen.add(a);todo.extend(deps[a])
 shape[i]=seen
 print(i,len(seen),sum(base[a]for a in seen),flush=True)
print('overlap common-low and matching',len(shape[147157]&shape[150359]))
