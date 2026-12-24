import json,gzip
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
with open('forcing-all-rows.txt','w')as f:
 for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
  if typ!='node':continue
  sid,i,r=obj;P=r['P'];k=r['k'];b=r['b'];rule=r['rule']
  g=len(rule[1]) if rule[0]=='grouped' else 0
  print(sid,i,len(P),k,b,g,*P,file=f)
