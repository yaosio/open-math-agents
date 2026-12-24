"""Check correspondence of independently verified child refutations to
larger comparison states. Supports single DAGs and combined DAG manifests.
This does not replace the independent refutation checker."""
import json,sys,re,os,gzip,pathlib
from projection_bound import add
from disk_oracle import normalize
from forward_lower import same
prefix=os.environ.get('SPLIT_PREFIX','split-choice')
base=int(os.environ.get('SPLIT_ID_BASE','-1'))
D=json.load(open(prefix+'s.json'));n,k,b,*P=map(int,open(os.environ.get('SPLIT_PARENT','prefix-case-33.txt')).read().split());P=tuple(P);covered=set();matched=set()
for f in sys.argv[1:]:
 with (gzip.open(f,'rt') if f.endswith('.gz') else open(f)) as h:d=json.load(h)
 for item in d.get('manifest',[{'file':f,'roots':[d['root']]}]):
  name=pathlib.Path(item['file']).name
  m=re.search(re.escape(prefix)+r'-(\d+)(?:-projected|-maxlocks|-locks|-final|-alternate)?-no\.json',name)
  if m:z=int(m.group(1))
  elif base>=0 and (m:=re.match(r'(\d+)-no\.json',name)) and base<=int(m.group(1))<base+100:z=int(m.group(1))-base
  else:continue
  assert len(item['roots'])==1
  r=d['nodes'][item['roots'][0]];s=D['children'][z]
  alt='-alternate-no.json' in name
  assert r['b']==s['b']==b-1
  if not alt:assert same(tuple(s['P']),s['k'],tuple(r['P']),r['k'])
  matched.add(z)
  for x,y,orient in D['chosen'][str(z)]:
   Q,j=normalize(add(P,x,y) if (orient^alt)==0 else add(P,y,x),k)
   assert same(Q,j,tuple(r['P']),r['k'])
   covered.add((x,y))
assert matched,'no matching child roots'
print('Verified',len(covered),'full first-comparison mappings from',len(matched),'checked child roots',sorted(covered))
json.dump(sorted(covered),open(prefix+'-cover.json','w'))
