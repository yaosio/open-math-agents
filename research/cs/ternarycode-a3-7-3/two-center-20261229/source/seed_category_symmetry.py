"""Quotient candidate repair seeds by the two-anchor-preserving isometry group."""
import json,itertools,sys
j=json.load(open(sys.argv[1]));cats=j['cats'];slots=j['slots'];D={};R={}
for c,x,v in slots:
 R[x]=(c,len(D.get(c,[])));D.setdefault(c,[]).append(x)
lookup={(tuple(p),u):i for i,(p,u,s,t) in enumerate(cats)}
perms=[]
for a in itertools.permutations(range(3)):
 for b in itertools.permutations(range(4)):
  for swap in [False,True]:
   m={}
   for x,(i,k) in R.items():
    p,u,*_=cats[i];q=tuple((1-p[j])%3 if swap else p[j] for j in a);v=sum(1<<b[j] for j in range(4) if u>>j&1)
    m[x]=D[lookup[q,v]][k]
   perms.append(m)
seen={}
for rec in json.load(open(sys.argv[2])):
 B=rec['base'];q=min(tuple(sorted(p[x] for x in B)) for p in perms)
 if q in seen:seen[q].append(rec['case'])
 else:seen[q]=[rec['case']]
print('seed category patterns',sum(map(len,seen.values())),'->',len(seen),'isometry classes')
print(list(seen.values()))
