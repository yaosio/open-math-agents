"""A smaller terminal from a larger native proof is an external input,
not a proved lower bound. Audit previously selected layer-2 source
maps against their original target size. Retain only genuine same-size
reconstructed nodes or independently justified median references."""
import gzip,json,sqlite3,struct,collections,time
from pathlib import Path
from disk_oracle import normalize
files=Path('root-layer2-all-sources.txt').read_text().splitlines()
meta=[]
for f in files:
 level=int(Path(f.removesuffix('.json')).read_text().split()[1])
 d=json.load(open(f));sizes=[len(normalize(tuple(r['P']),r['k'])[0])for r in d['nodes']]
 meta.append((level,sizes))
c=sqlite3.connect('file:verified-strata-index.sqlite?mode=ro',uri=True)
t=time.monotonic();stats=collections.Counter()
with gzip.open('root-layer2-remaining.txt.maps.jsonl.gz.verified.gz','rt')as src,open('root-layer2-suspect.txt','w')as out:
 for line in src:
  i,r,mp=json.loads(line)
  if r[0]!='stratum-node':continue
  sid,j=r[1:];level,sizes=meta[sid];size=sizes[j]
  if size==level:stats['genuine']+=1;continue
  stats['smaller conditional terminal']+=1
  n,k,v,a=c.execute('SELECT n,k,v,P FROM req WHERE layer=2 AND id=?',(i,)).fetchone()
  print(i,n,k,v,*struct.unpack('<'+'H'*n,a),file=out)
print('AUDIT',stats,'sec',round(time.monotonic()-t,1))
