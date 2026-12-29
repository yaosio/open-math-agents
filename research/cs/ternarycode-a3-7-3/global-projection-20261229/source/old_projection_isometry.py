from mixed_projection_isometry import *
import tarfile
G=collections.defaultdict(list)
with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
 for i in range(1,4):
  W=[tuple(map(int,l)) for l in tar.extractfile(f'orbseed-{i}.txt').read().decode().splitlines() if len(l)==7]
  for coords in itertools.combinations(range(7),2):
   P=sorted(tuple(w[k] for k in range(7) if k not in coords) for w in W)
   q,_,_=canon(P);G[q].append((i,coords))
good={(3,(0,1))}
for f in ['projection2-swap1','projection2-ball-swap1','projection2-pruned-swap1','projection2-orbit-swap1','projection2-colorcap-swap1']:
 for r in json.load(open('/tmp/a373-'+f+'-manifest.json')):
  if r['verified']:good.add((int(r['seed'].split('.')[0].split('-')[-1]),tuple(r['coords'])))
raw=list(G.values());covered=[g for g in raw if any(x in good for x in g)];open_=[g for g in raw if not any(x in good for x in g)]
print('classes',len(raw),'covered',len(covered),'coordinate cases',sum(map(len,covered)),'of63','open',open_,flush=True)
json.dump(dict(classes=raw,covered=covered,open=open_),open('/tmp/a373-old-proj-isometry.json','w'),indent=2)
