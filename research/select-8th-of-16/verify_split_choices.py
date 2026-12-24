"""Check correspondence of individually verified child refutations to
the larger comparison state. The child proof itself must already pass
the independent refutation checker."""
import json,sys,re,os
from projection_bound import add
from disk_oracle import normalize
from forward_lower import same
prefix=os.environ.get('SPLIT_PREFIX','split-choice')
D=json.load(open(prefix+'s.json'));n,k,b,*P=map(int,open(os.environ.get('SPLIT_PARENT','prefix-case-33.txt')).read().split());P=tuple(P);covered=[]
for f in sys.argv[1:]:
 z=int(re.search(re.escape(prefix)+r'-(\d+)(?:-projected|-maxlocks)?-no\.json',f).group(1));d=json.load(open(f));r=d['nodes'][d['root']];s=D['children'][z]
 assert r['b']==s['b']==b-1 and same(tuple(s['P']),s['k'],tuple(r['P']),r['k'])
 for x,y,orient in D['chosen'][str(z)]:
  Q,j=normalize(add(P,x,y) if orient==0 else add(P,y,x),k)
  assert same(Q,j,tuple(s['P']),s['k'])
  covered.append([x,y])
print('Verified',len(covered),'full first-comparison mappings from checked child proofs',covered)
json.dump(covered,open(prefix+'-cover.json','w'))
