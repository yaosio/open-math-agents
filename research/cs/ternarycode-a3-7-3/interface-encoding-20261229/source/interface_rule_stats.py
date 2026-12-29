import json,collections,itertools,time
rules=json.load(open('/tmp/a373-interface-master-rules.json'))
G=collections.defaultdict(collections.Counter)
for a,b,q,m in rules:G[a,b][m]+=1
pairs=0;triples=0
for C in G.values():
 for (a,n),(b,m) in itertools.combinations(C.items(),2):
  if not (a&b):pairs+=n*m
 for (a,n),(b,m),(c,k) in itertools.combinations(C.items(),3):
  if a&b and a&c and b&c and not a&b&c:triples+=n*m*k
print('incompatible fragment-pairs',pairs,'minimal incompatible fragment-triples',triples,'pair types',len(G))
