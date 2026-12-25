#!/usr/bin/env python3
"""Split an exact deletion checkpoint into disjoint independently resumable
shards; verify byte-for-byte coverage of the states. The original frontier
must not also be resumed; only if every shard is EXHAUSTED is its union
exhausted. Duplicate textual states, if present, are retained by index.
"""
from pathlib import Path
import argparse,hashlib,json
p=argparse.ArgumentParser();p.add_argument('checkpoint');p.add_argument('shards',type=int);p.add_argument('prefix');a=p.parse_args()
src=Path(a.checkpoint).read_text().splitlines();n,L,g,au,count=map(int,src[0].split());assert len(src)==1+2*n*count and a.shards>0
states=[src[1+2*n*i:1+2*n*(i+1)]for i in range(count)]
# Large available-rule counts tend to represent more remaining work.
# Distribute them round-robin (not a guaranteed cost estimate).
def size(st):return sum(int(row.split()[0]).bit_count()for row in st)
order=sorted(range(count),key=lambda i:(-size(states[i]),i));manifest={'n':n,'L':L,'goal':g,'allused':au,'source_sha256':hashlib.sha256(Path(a.checkpoint).read_bytes()).hexdigest(),'states':count,'shards':[]}
seen=[]
for j in range(a.shards):
 ids=sorted(order[j::a.shards]);seen.extend(ids);path=Path(f'{a.prefix}-{j:02d}.ckpt')
 if path.exists():raise SystemExit(f'avoid overwriting existing {path}')
 body=f'{n} {L} {g} {au} {len(ids)}\n'+''.join(''.join(r+'\n'for r in states[i])for i in ids);path.write_text(body)
 manifest['shards'].append({'file':str(path),'indices':ids,'sha256':hashlib.sha256(path.read_bytes()).hexdigest()})
assert sorted(seen)==list(range(count))
Path(f'{a.prefix}-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print('Verified partition of',count,'states into',a.shards,'shards')
