"""Combine independently produced proof DAG files into one verifier
batch (disjoint union, with child/root indices remapped). It adds no
logical claim; each root and every child still undergoes verification."""
import json,sys,pathlib,gzip
out=sys.argv[1];paths=sys.argv[2:];nodes=[];roots=[];manifest=[]
for name in paths:
 with (gzip.open(name,'rt') if name.endswith('.gz') else open(name)) as f:d=json.load(f)
 off=len(nodes);rs=d.get('roots',[d['root']])
 manifest.append({'file':name,'roots':[i+off for i in rs]});roots.extend(i+off for i in rs)
 for r in d['nodes']:
  r=r.copy()
  if 'children' in r:r['children']=[j+off for j in r['children']]
  if 'rejects' in r:
   r['rejects']=[a[:3]+[a[3]+off]+a[4:] if a[2]>=0 else a for a in r['rejects']]
  nodes.append(r)
assert roots
json.dump({'root':roots[0],'roots':roots,'nodes':nodes,'manifest':manifest},open(out,'w'),separators=(',',':'))
print('combined',len(paths),'files',len(roots),'roots',len(nodes),'nodes')
