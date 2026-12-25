import itertools,subprocess,re
from collections import deque
from literal_surplus_topologies import skeletons,build
for n in (2,3):
 N=1<<n;m=2*n;count=0;best=0;foundtypes=set();tops={}
 # independently recognize unlabeled skeletons by direct permutation orbit on adjacency row bit patterns.
 perms=list(itertools.permutations(range(m)))
 for i,t in enumerate(skeletons(m)):
  E,_=build(m,t)
  for p in perms:tops[tuple(sorted((p[a],p[b])for a,b in E))]=i
 for branch in range(m):
  opts=[list(itertools.combinations([b for b in range(m)if a!=b],2 if a==branch else 1))for a in range(m)]
  for rows in itertools.product(*opts):
   inc=[0]*m
   for row in rows:
    for b in row:inc[b]+=1
   if not all(inc):continue
   E=tuple((a,b)for a,row in enumerate(rows)for b in row);count+=1
   assert E in tops,E;foundtypes.add(tops[E])
   q=deque([0]);D={0:0}
   while q:
    u=q.popleft()
    for a,e in E:
     if (u>>(a//2)&1)!=a%2 or (u>>(e//2)&1)==e%2:continue
     v=u^(1<<(e//2))
     if v not in D:D[v]=D[u]+1;q.append(v)
   best=max(best,max(D.values()))
 assert len(foundtypes)==len(skeletons(m))
 fn=f'literal-surplus1-n{n}.txt'
 subprocess.run(['python','literal_surplus_topologies.py',str(n),fn],check=True)
 for canon in (0,1):
  s=subprocess.check_output(['./literal_surplus_search',fn,'999','0',str(canon)],text=True)
  v=re.search(r'DONE .* best (\d+) seconds',s)
  assert v and int(v[1])==best,(n,s,best)
 print('n',n,'labeled digraphs',count,'unlabeled skeletons',len(foundtypes),'independent max',best)
