import json,itertools,collections
D=[list(map(int,l.split()))[1:]for l in open('a49-B18-m3-complete-orbits.txt')];a=json.load(open('a49-B18-root9-k4-orbits.json'))[9]
# exact GL4 orbit membership of the sole survivor.
G=[]
for x in range(1,16):
 for y in set(range(16))-{0,x}:
  S={0,x,y,x^y}
  for z in set(range(16))-S:
   U=S|{v^z for v in S}
   for w in set(range(16))-U:G.append(tuple((x if i&1 else 0)^(y if i&2 else 0)^(z if i&4 else 0)^(w if i&8 else 0)for i in range(16)))
orb={tuple(sorted(g[x]for x in a))for g in G}
def proj(x,y):
 # construct basis starting with x,y, complement from units
 b=[x,y];S={0,x,y,x^y}
 for i in range(6):
  z=1<<i
  if z not in S:b.append(z);S|={v^z for v in S}
 assert len(b)==6
 f={}
 for u in range(64):
  v=0
  for j,z in enumerate(b):
   if u>>j&1:v^=z
  f[v]=u>>2
 return f
stats=collections.Counter();P=[]
for i,A in enumerate(D):
 if len(set(A))!=12 or 0 in A:stats['repeat_or_zero']+=1;continue
 S=set(A);tris={tuple(sorted([x,y,x^y]))for x,y in itertools.combinations(A,2)if x^y in S}
 good=True
 for x,y,z in tris:
  f=proj(x,y);c=tuple(sorted(f[v]for v in A if f[v]))
  if c not in orb:good=False;break
 if good:P.append((i,A));stats['sumfree' if not tris else 'triangles_keep']+=1
 else:stats['triangle_excluded']+=1
print('sole orbit size',len(orb),'stats',stats,'survivors',len(P));json.dump(P,open('a49-B18-m3-complete-tri-rem.json','w'))
