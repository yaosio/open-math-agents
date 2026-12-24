"""Extract reproducible stratified sample of actual grouped refutation nodes."""
import json,gzip,random,collections,struct
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
R=random.Random(162657);by=collections.defaultdict(list);count=collections.Counter()
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 sid,i,r=obj;P=r['P'];k=r['k'];b=r['b'];rule=r['rule']
 if rule[0]!='grouped':continue
 key=(len(P),b);count[key]+=1
 row=(sid,i,P,k,b,len(rule[1]))
 if len(by[key])<60:by[key].append(row)
 else:
  j=R.randrange(count[key])
  if j<60:by[key][j]=row
with open('weighted-graph-sample.txt','w')as f:
 for key,rows in sorted(by.items()):
  for sid,i,P,k,b,g in rows:print(sid,i,len(P),k,b,g,*P,file=f)
print('strata',len(by),'sample',sum(map(len,by.values())),'total',sum(count.values()))
