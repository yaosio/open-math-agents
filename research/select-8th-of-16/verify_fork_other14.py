"""Independent weighted YES replay with recursive ordinary checkpoint
provenance. A checkpoint row is only a pointer to a candidate proof;
no numeric value is accepted from the checkpoint alone."""
import json,sys,collections,gzip,os
from pathlib import Path
from backward_contracts import U
from projection_bound import add,TABLE,solved,below,bits
from disk_oracle import normalize,colors,degree_key,iso
from forward_lower import same as ordinary_same
D=json.load(open(sys.argv[1]));A=D['nodes'];weight=D['weight']
U0=U()
for P,k,v,src in json.load(open('combined-upper.json')):U0.insert(tuple(P),k,v,src)
ci=collections.defaultdict(list)
source_cache={};ordinary_done=set();ordinary_active=set();stats=collections.Counter();missing=[]
compact=Path('fork-other-extreme14-dependencies.json')
if compact.exists():
 for filename,rows in json.load(open(compact)).items():
  idx=collections.defaultdict(list)
  for i,row in enumerate(rows):
   p,k=normalize(tuple(row['P']),row['k'])
   key=degree_key(p,k);idx[key].append((i,p,k,row['b']))
   ci[key].append((p,k,row['b'],filename))
  source_cache[filename]=(rows,idx)
else:
 for p,k,v,src in json.load(open('checkpoint-round92-upper.json')):
  p,k=normalize(tuple(p),k);ci[degree_key(p,k)].append((p,k,v,src))
for a in ci.values():a.sort(key=lambda r:r[2])
def load_source(src):
 if src not in source_cache:
  path=Path(src)
  if not path.exists() and Path(src+'.gz').exists():path=Path(src+'.gz')
  if not path.exists():source_cache[src]=None;return None
  d=json.load(gzip.open(path,'rt')if str(path).endswith('.gz')else open(path))
  rows=d['nodes'];idx=collections.defaultdict(list)
  for i,r in enumerate(rows):
   q,k=normalize(tuple(r['P']),r['k']);idx[degree_key(q,k)].append((i,q,k,r['b']))
  source_cache[src]=(rows,idx)
 return source_cache[src]
def base_upper(P,k,b):
 P,k=normalize(P,k)
 if solved(P,k):return True
 v,_=U0.get(P,k)
 fb=TABLE[len(P)][min(k,len(P)+1-k)-1]
 return b>=fb or (v is not None and v<=b)
def verify_ordinary(src,i):
 key=src,i
 if key in ordinary_done:return True
 if key in ordinary_active:return False
 Z=load_source(src)
 if Z is None:return False
 rows,_=Z
 if not 0<=i<len(rows):return False
 r=rows[i];P=tuple(r['P']);k=r['k'];b=r['b'];n=len(P)
 if b<0 or not 1<=k<=n:return False
 assert all((P[x]>>x&1)==0 and all(P[y]&~P[x]==0 for y in bits(P[x])) for x in range(n))
 ordinary_active.add(key)
 try:
  if 'pair' in r:
   x,y=r['pair']
   assert x!=y and not((P[x]|below(P)[x])>>y&1)
   for u,v,j in [(x,y,r['children'][0]),(y,x,r['children'][1])]:
    q,kk=normalize(add(P,u,v),k);rr=rows[j]
    assert rr['b']==b-1 and ordinary_same(q,kk,tuple(rr['P']),rr['k'])
    if not verify_ordinary(src,j):return False
   stats['ordinary joins']+=1
  else:
   if not has_upper(P,k,b):return False
   stats['ordinary terminals']+=1
  ordinary_done.add(key);U0.insert(P,k,b,('replayed checkpoint',src,i))
  return True
 finally:ordinary_active.remove(key)
def has_upper(P,k,b):
 P,k=normalize(P,k)
 if b<0:return False
 if base_upper(P,k,b):return True
 choices=ci.get(degree_key(P,k),[])
 if k==len(P)+1-k:choices=choices+ci.get(degree_key(below(P),k),[])
 seen=set()
 for q,j,v,src in choices:
  if v>b or not ordinary_same(P,k,q,j):continue
  if src in seen:continue
  seen.add(src);Z=load_source(src)
  if Z is None:continue
  rows,idx=Z
  candidates=idx.get(degree_key(P,k),[])
  if k==len(P)+1-k:candidates=candidates+idx.get(degree_key(below(P),k),[])
  for i,r,kk,c in candidates:
   if c<=b and ordinary_same(P,k,r,kk) and verify_ordinary(src,i):return True
 return False
# Reuse the independent normalization/isomorphism and marked verification
# algorithm verbatim, but require recursive evidence for every new anchor.
src=Path('verify_multi_yes.py').read_text()
src=src[src.index('def norm('):]
src=src.replace("norm((0,)*n,k,m,b)","norm(add((0,)*n,0,1),k,m,b)")
src=src.replace('assert upper(P,k)<=b-weight*m.bit_count(), (i,row(i),upper(P,k))','assert has_upper(P,k,b-weight*m.bit_count()), (i,row(i),upper(P,k))')
exec(src)
print('Replayed checkpoint evidence',len(ordinary_done),dict(stats),'source files',len(source_cache))
print("Checkpoint sources:",sorted(source_cache))

if not compact.exists():
 out={}
 for filename in sorted({f for f,i in ordinary_done}):
  rows,_=source_cache[filename]
  ids=sorted(i for f,i in ordinary_done if f==filename)
  remap={i:j for j,i in enumerate(ids)}
  new=[]
  for i in ids:
   row=dict(rows[i])
   if 'children' in row:row['children']=[remap[j] for j in row['children']]
   new.append(row)
  out[filename]=new
 compact.write_text(json.dumps(out,separators=(',',':')))
