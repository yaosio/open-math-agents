"""Check correspondence of individually verified child refutations to
the larger comparison state. The child proof itself must already pass
the independent refutation checker."""
import json,sys,re
from projection_bound import add
from disk_oracle import normalize
from forward_lower import same
D=json.load(open('split-choices.json'));n,k,b,*P=map(int,open('prefix-case-33.txt').read().split());P=tuple(P);covered=[]
for f in sys.argv[1:]:
 z=int(re.search(r'split-choice-(\d+)(?:-projected|-maxlocks)?-no\.json',f).group(1));d=json.load(open(f));r=d['nodes'][d['root']];s=D['children'][z]
 assert r['b']==s['b']==b-1 and same(tuple(s['P']),s['k'],tuple(r['P']),r['k'])
 for x,y,orient in D['chosen'][str(z)]:
  Q,j=normalize(add(P,x,y) if orient==0 else add(P,y,x),k)
  assert same(Q,j,tuple(s['P']),s['k'])
  covered.append([x,y])
print('Verified',len(covered),'full first-comparison mappings from checked child proofs',covered)
json.dump(covered,open('split-choice-cover.json','w'))
