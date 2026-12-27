"""All [12,4,4] evaluation profiles with zero columns permitted."""
import itertools,json,time,collections
P=set()
for extra in itertools.combinations_with_replacement(range(1,16),8):
 a=tuple(sorted((1,2,4,8)+extra))
 if all(sum((u&v).bit_count()%2 for v in a)>=4 for u in range(1,16)):P.add(a)
print('normalized',len(P),flush=True)
G=[]
for a in range(1,16):
 for b in set(range(16))-{0,a}:
  S={0,a,b,a^b}
  for c in set(range(16))-S:
   U=S|{x^c for x in S}
   for d in set(range(16))-U:
    G.append(tuple((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)^(d if x&8 else 0)for x in range(16)))
R=[];K=[]
while P:
 a=min(P); C=collections.Counter(a);orbit={tuple(sorted(g[x]for x in a))for g in G};P-=orbit;R.append(a)
 # stabilizer gamma orbits (gamma transforms as point, Walsh centroid is XOR point).
 gs=[g for g in G if collections.Counter(g[x]for x in a)==C]
 q=set(range(16));fs=[]
 while q:
  v=min(q);fs.append(v);q-={g[v]for g in gs}
 K.append(fs)
 print(len(R)-1,a,'gamma reps',fs,flush=True)
json.dump(R,open('a49-19-root7-orbits.json','w'));json.dump(K,open('a49-19-root7-centroids.json','w'))
with open('a49-19-root7.in','w')as f:
 for i,(a,z) in enumerate(zip(R,K)):
  for gamma in z:print(i,gamma,*[a.count(x)+7*(x==0)for x in range(16)],file=f)
print('orbits',len(R),'marked',sum(map(len,K)))
