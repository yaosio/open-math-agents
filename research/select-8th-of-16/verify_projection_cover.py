"""Check the reference mapping from individually verified smaller NO
targets to tight-cut exclusions in a larger state. No claim that a
target is NO unless its separate proof is verified."""
import sys,json,collections,pathlib,re,gzip,os
from forward_lower import same
from projection_bound import add,below,induced,bits
from disk_oracle import normalize
from max_deletion_constraints import lb
D=json.load(open(os.environ.get("SELECTION_PROJECTION_TARGETS","projection-targets.json")))['targets'];covered=collections.defaultdict(set)
ids=[]
roots=[]
for path in sys.argv[1:]:
 with (gzip.open(path,'rt') if path.endswith('.gz') else open(path)) as h:f=json.load(h)
 if 'manifest' in f:
  for item in f['manifest']:
   for root in item['roots']:roots.append((item['file'],f['nodes'][root]))
 else:roots.append((path,f['nodes'][f['root']]))
for path,r in roots:
 i=int(re.search(r'(\d+)-no\.json',path).group(1));ids.append(i);t=D[i]
 assert r['b']==t['b'] and same(tuple(t['P']),t['k'],tuple(r['P']),r['k'])
 for filename,x,y,u,x0,y0 in t['refs']:
  n,k,b,*P=map(int,open(filename).read().split());P=tuple(P);B=below(P)
  assert not P[u] and u not in (x,y) and (x0,y0) in ((x,y),(y,x))
  assert not((P[x]|B[x])>>y&1)
  S=((1<<n)-1)^(1<<u);Q=induced(P,S);c=int(not B[u]);v=lb(Q,k)
  assert v+c==b and t['b']==v-1
  idx={k:j for j,k in enumerate(bits(S))};W,j=normalize(add(Q,idx[x0],idx[y0]),k)
  assert same(W,j,tuple(t['P']),t['k'])
  covered[filename].add((x,y))
print('VERIFIED',len(ids),'target-to-tight-cut mappings:',{k:len(v) for k,v in covered.items()},flush=True)
json.dump({'ids':ids,'covered':{k:sorted(v) for k,v in covered.items()}},open(os.environ.get("PROJECTION_COVER_OUTPUT","projection-verified-cover.json"),"w"),separators=(',',':'))
