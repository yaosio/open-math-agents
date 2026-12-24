"""Split the identical 32k-group clustered parent pilot across smaller lane batches."""
import json,sys,gzip
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
idx=json.load(open('global-exact-index.json'));ids={(s,i):id for s,i,id in idx['nodes']}
lists=[]
for mode in [0,1]:lists.extend(json.load(open(f'cluster8192-pilot-{mode}.json')))
target={p for a in lists for p in a};counts={}
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 s,i,r=obj; p=ids[s,i]
 if p in target:counts[p]=len(r['rule'][1])
for width in [1024,2048,4096]:
 batches=[];a=[];n=0
 for parentList in lists:
  for p in parentList:
   k=counts[p];assert k<=width
   if n+k>width:batches.append(a);a=[];n=0
   a.append(p);n+=k
  if a:batches.append(a);a=[];n=0
 json.dump(batches,open(f'parallel-pilot-{width}.json','w'))
 print(width,'batches',len(batches),'groups',sum(counts.values()))
