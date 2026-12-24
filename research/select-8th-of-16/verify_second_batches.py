"""Independently replay second-stratum sources. Only the first stratum's
same-size reconstructed nodes are imported (not smaller numeric base
assumptions). Their strict smaller dependencies remain explicit."""
from pathlib import Path
s=open('verify_proved_batches.py').read()
p=s.index('del G')+len('del G')
exec(s[:p])
N=0
for fn in Path('root-layer2-all-sources.txt').read_text().splitlines():
 target=int(Path(fn.removesuffix('.json')).read_text().split()[1])
 d=json.load(open(fn))
 for r in d['nodes']:
  P,k=normalize(tuple(r['P']),r['k']);v=r['b']+1
  if len(P)!=target or v<=0:continue
  db[key(P,k)].append((P,k,v));N+=1
print('imported conditional same-size source nodes',N,flush=True)
exec(s[p:])
