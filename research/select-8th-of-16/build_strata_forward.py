"""Only include same-size proof nodes of each stratum. A node smaller
than its source's target size may be a published numerical assumption;
never promote those as reconstructed facts."""
import sys,json,struct,collections
from pathlib import Path
from disk_oracle import normalize
stats=collections.Counter()
with open(sys.argv[2],'wb')as f:
 for fn in Path(sys.argv[1]).read_text().splitlines():
  target=int(Path(fn.removesuffix('.json')).read_text().split()[1])
  d=json.load(open(fn))
  for r in d['nodes']:
   P,k=normalize(tuple(r['P']),r['k']);v=r['b']+1
   if len(P)!=target or v<=0:continue
   f.write(struct.pack('<BBB16H',len(P),k,v,*P,*([0]*(16-len(P)))))
   stats[target]+=1
print('same-size reconstructed records',stats,'total',sum(stats.values()))
