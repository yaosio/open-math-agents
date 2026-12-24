import json,gzip
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
ids={};records=[];root=None
def refs(x):
 if isinstance(x,list):
  if len(x)==3 and x[0]=='node':yield tuple(x[1:])
  else:
   for a in x:
    if isinstance(a,list):yield from refs(a)
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ=='root':root=tuple(obj)
 elif typ=='node':
  sid,i,r=obj;key=(sid,i);ids[key]=len(records);g=len(r['rule'][1])if r['rule'][0]=='grouped'else 0
  records.append((sid,i,g,sorted({ids[a]for a in refs(r['rule'])})))
with open('forcing-dependency-graph.txt','w')as f:
 print(len(records),ids[root],file=f)
 for sid,i,g,d in records:print(sid,i,g,len(d),*d,file=f)
