import itertools,json
G=[]
for a in range(1,16):
 for b in set(range(16))-{0,a}:
  S={0,a,b,a^b}
  for c in set(range(16))-S:
   U=S|{v^c for v in S}
   for d in set(range(16))-U:G.append(tuple((a if i&1 else 0)^(b if i&2 else 0)^(c if i&4 else 0)^(d if i&8 else 0)for i in range(16)))
P=set(itertools.combinations(range(1,16),6));R=[]
while P:
 a=min(P);orb={tuple(sorted(g[x]for x in a))for g in G};hit=P&orb;P-=hit
 H=sorted(set(range(1,16))-set(a));basis=[];span={0}
 for x in range(1,1<<9):
  z=0
  for j,h in enumerate(H):
   if x>>j&1:z^=h
  if z==0 and x not in span:basis.append(x);span|={y^x for y in span}
 assert len(basis)==5
 cols=[sum(((x>>j)&1)<<i for i,x in enumerate(basis))for j in range(9)]
 R.append(cols);print('orbit',len(R)-1,'complement',a,'size',len(hit),'cols',cols)
json.dump(R,open('a49-B18-m3-root9-orbits.json','w'))
