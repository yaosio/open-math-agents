import json,pathlib
for p in pathlib.Path(__file__).with_name('cases').glob('*.json'):
 d=json.loads(p.read_text());pairs={tuple(x):i for i,x in enumerate(d['pairlist'])}
 from itertools import combinations
 with open(p.with_suffix('.txt'),'w')as f:
  print(len(d['candidates']),file=f);print(*d['caps'],file=f)
  specials=[i for i,c in enumerate(d['caps'])if c>4];print(len(specials),*specials,file=f)
  for b in d['candidates']:
   print(*(x-2 for x in b),*(pairs[tuple(sorted(z))]for z in combinations(b,2)),file=f)
