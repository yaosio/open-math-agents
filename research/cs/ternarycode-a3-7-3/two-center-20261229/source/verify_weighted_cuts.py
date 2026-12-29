"""Literal support/prefix verification of weighted triangles and 4-color K5 cuts."""
import json,sys,itertools
j=json.load(open(sys.argv[1]));cats=j['cats'];S={x:cats[k] for k,x,sg in j['slots']}
def B(x,y):
 p,u,*_=S[x];q,v,*_=S[y]
 return sum(a!=b for a,b in zip(p,q))+(u|v).bit_count()-3
tri=json.load(open('/tmp/a373-weighted-triangles.json'))
for a,b,c in tri:
 assert B(a,b)+B(a,c)+B(b,c)<(S[a][1]&S[b][1]&S[c][1]).bit_count()
print('weighted triangles',len(tri),'verified')
K=json.load(open('/tmp/a373-projection-k5-reduced.json'))
for q in K:
 mask=15
 for x in q:mask&=S[x][1]
 assert any(all(B(x,y)<t.bit_count() for x,y in itertools.combinations(q,2)) for t in range(16) if t&mask==t and t.bit_count()==2)
print('new 4-color clique cuts',len(K),'verified')
