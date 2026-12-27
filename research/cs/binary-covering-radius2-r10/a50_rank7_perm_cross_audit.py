import json,itertools,collections
x=json.load(open('rank7-perm-neartile.json'))
P=list(itertools.permutations(range(8)));O=x['orbits'];R=x['representatives']
# independently check canonical orbit labels under generators of AGL3 x AGL3
G=[]
for i in range(3):G.append(tuple(j^(1<<i)for j in range(8)))
for i,j in [(0,1),(1,2)]:G.append(tuple(z^(((z>>i)^(z>>j))&1)*((1<<i)|(1<<j))for z in range(8)))
G.append(tuple(z^((z>>1&1)<<0)for z in range(8)))
D={p:i for i,p in enumerate(P)}
# verify closure and connectedness of each stated orbit.
for r,rep in enumerate(R):
 root=tuple(rep);seen={root};L=[root]
 for p in L:
  for g in G:
   for q in (tuple(p[g[i]]for i in range(8)),tuple(g[p[i]]for i in range(8))):
    assert O[D[q]]==r
    if q not in seen:seen.add(q);L.append(q)
 assert len(seen)==O.count(r)
 print('orbit',r,len(seen))
for i,p in enumerate(R):
 H=collections.Counter()
 for j,q in enumerate(P):
  v=sum(len({p[x]^q[x^a]for x in range(8)})for a in range(8))
  H[O[j],v]+=1
 m=[max(v for (k,v) in H if k==j)for j in range(4)]
 assert all(m[j]<=48 for j in range(4)if i!=0 or j!=0)
 print(i,'maximum cross sum by rank',m)
