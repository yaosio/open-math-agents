import json,collections
def normal(A):
 b=[];S={0}
 for a in A:
  if a not in S:b.append(a);S|={x^a for x in S}
 assert len(b)==6
 f={}
 for u in range(64):
  z=0
  for i,x in enumerate(b):
   if u>>i&1:z^=x
  f[z]=u
 return tuple(sorted(f[x]for x in A if f[x] not in (1,2,4,8,16,32)))
def sig(a):
 w=[sum((x&u).bit_count()%2 for x in a) for u in range(64)]
 return tuple(sorted(w)),tuple(sorted(tuple(sorted(w[u]for u in range(1,64)if (u&x).bit_count()%2)) for x in set(a)))
def equiv(a,targets):
 # Coordinate permutations and basis exchanges generate all normalized images.
 m=normal(a);seen={m};Q=[m];out=[]
 for r in Q:
  if r in targets:out+=targets[r]
  for i in range(5):
   s=tuple(sorted(x^(3<<i) if ((x>>i)^(x>>(i+1)))&1 else x for x in r))
   if s not in seen:seen.add(s);Q.append(s)
  for v in r:
   for i in range(6):
    if not(v>>i&1):continue
    s=tuple(sorted(v if x==v else x^(v^(1<<i)) if x>>i&1 else x for x in r))
    if s not in seen:seen.add(s);Q.append(s)
 return out,len(seen)
old=json.load(open('a49-B18-m3-triangle-filter-rem.json'));new=json.load(open('a49-B18-m3-complete-tri-rem.json'))
oldby=collections.defaultdict(list)
for i,a in old:oldby[sig(a)].append((i,a))
matches=[];missing=[]
for i,a in new:
 candidates=oldby[sig(a)];d=collections.defaultdict(list)
 for j,b in candidates:d[normal(b)].append(j)
 if d:
  found,n=equiv(a,d)
 else:found=[];n=0
 print(i,'matched',found,'orbit-size',n,flush=True)
 if not found:missing.append((i,a))
 else:matches.append((i,found))
print('missing',missing,flush=True)
json.dump({'matched':matches,'missing':missing},open('a49-B18-m3-complete-matches.json','w'))
