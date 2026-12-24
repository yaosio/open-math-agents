"""Replace ONLY provenance-audited invalid layer-2 source maps.
All replacement relation embeddings are explicitly checked, and native
source nodes must be on their source's genuine reconstructed size."""
import sqlite3,gzip,json,struct,collections
from pathlib import Path
from functools import lru_cache
from disk_oracle import normalize
from chronological_dominance import inclusion
from projection_bound import bits,below
c=sqlite3.connect('verified-strata-index.sqlite')
files=Path('root-layer5-prior-sources.txt').read_text().splitlines()
@lru_cache(None)
def load(f):
 level=int(Path(f.removesuffix('.json')).read_text().split()[1])
 A=json.load(open(f))['nodes'];return level,A
def get(i):
 n,k,v,p=c.execute('SELECT n,k,v,P FROM req WHERE layer=2 AND id=?',(i,)).fetchone()
 return tuple(struct.unpack('<'+'H'*n,p)),k,v
def validate(P,k,v,Q,j,w):
 Q,j=normalize(tuple(Q),j);assert len(P)==len(Q) and w>=v and k==j
 f=inclusion(P,Q)
 if f is None and 2*k==len(P)+1:P=below(P);f=inclusion(P,Q)
 assert f is not None and sorted(f)==list(range(len(P))) and all(Q[f[x]]>>f[y]&1 for x,row in enumerate(P)for y in bits(row))
orig={int(l.split()[0])for l in open('root-layer2-suspect.txt')};seen=set();stats=collections.Counter()
with gzip.open('root-layer2-suspect-repaired.txt.maps.jsonl.gz','rt')as f:
 for l in f:
  i,r=json.loads(l);assert i in orig and i not in seen;seen.add(i)
  assert r[0]=='source';sid,j=r[1:];fn=files[sid];level,A=load(fn);a=A[j]
  P,k,v=get(i);assert len(normalize(tuple(a['P']),a['k'])[0])==level
  validate(P,k,v,a['P'],a['k'],a['b']+1)
  c.execute('UPDATE maps SET payload=? WHERE layer=2 AND id=?',(json.dumps(['repair-source',fn,j]),i));stats['genuine repair']+=1
with gzip.open('root-provenance-dedup-maps.jsonl.gz','rt')as f:
 for l in f:
  i,j,*_=json.loads(l);assert i in orig and i not in seen;seen.add(i)
  c.execute('UPDATE maps SET payload=? WHERE layer=2 AND id=?',(json.dumps(['repair-target',j]),i));stats['repair target']+=1
assert seen==orig
c.commit()
print('VERIFIED provenance repair',stats)
