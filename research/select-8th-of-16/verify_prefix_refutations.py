"""Check that separately verified NO proof DAG roots exhaust the frontier."""
import json,sys,gzip
from forward_lower import same
depth=int(sys.argv[1]) if len(sys.argv)>1 else 15
nodes=json.load(open("symmetric-prefix-certificate.json"))["nodes"]
front=[i for i,r in enumerate(nodes) if r["b"]==28-depth and "direct" not in r]
for i in front:
 r=nodes[i]
 for suffix in ('final-no.json.gz','priority-no.json.gz','locked-no.json.gz','final-no.json','priority-no.json','locked-no.json','projected-no.json.gz','fast-no.json.gz','full-index.json.gz','witness.json.gz','no.json.gz','augmented.json.gz','projected-no.json','fast-no.json','full-index.json','witness.json','no.json','augmented.json'):
  f=f'prefix-case-{i}-{suffix}'
  try:
   with (gzip.open(f,'rt') if f.endswith('.gz') else open(f)) as h:c=json.load(h)
   break
  except FileNotFoundError:continue
 else:raise FileNotFoundError(i)
 s=c['nodes'][c['root']]
 assert r['b']==s['b']==28-depth and same(tuple(r['P']),r['k'],tuple(s['P']),s['k'])
 print(i,len(c['nodes']),'root matches',f)
print('Frontier exhausted, contingent on separately verified refutation DAGs:',front)
