from pathlib import Path
from itertools import combinations
from collections import Counter
import json
C=set(int(w,2)for w in Path('baseline-198.txt').read_text().split());T=json.loads(Path('plateau-switches-k6.json').read_text());F=C-set(w for a,b in T for w in a);U=F|{w for a,b in T for w in a+b}
def bad(a,b):return max((a&~b).bit_count(),(b&~a).bit_count())<=1
assert len(F)+sum(len(a)for a,b in T)==198
for i,(a,b)in enumerate(T):
 assert len(a)==len(b) and not any(bad(x,y)for x,y in combinations(a,2))and not any(bad(x,y)for x,y in combinations(b,2))
 assert all(not bad(x,y)for x in a+b for y in F)
 for c,d in T[:i]:assert all(not bad(x,y)for x in a+b for y in c+d)
def alpha_block(a,b,X):
 A=[w for w in a if all(not bad(w,x)for x in X)];B=[w for w in b if all(not bad(w,x)for x in X)]
 mates={}
 def dfs(w,seen):
  for v in B:
   if v in seen or not bad(w,v):continue
   seen.add(v)
   if v not in mates or dfs(mates[v],seen):mates[v]=w;return True
  return False
 for w in A:dfs(w,set())
 return len(A)+len(B)-len(mates)
assert all(alpha_block(a,b,[])==len(a)for a,b in T)
H=Counter();core=Counter();E=[]
for w in range(2048):
 if w in U:continue
 c=sum(bad(w,v)for v in F);loss=c+sum(len(a)-alpha_block(a,b,[w])for a,b in T)
 H[loss]+=1;core[c]+=1;E.append((w,c,loss))
print('core',len(F),'union',len(U),'switches',[len(a)for a,b in T],'outside',len(E))
print('core blockers histogram',dict(sorted(core.items())),'minimum loss across all partial block mixtures',dict(sorted(H.items())))
Path('plateau-cube.json').write_text(json.dumps({'core':sorted(F),'switches':T,'loss_hist':H,'core_hist':core}))
