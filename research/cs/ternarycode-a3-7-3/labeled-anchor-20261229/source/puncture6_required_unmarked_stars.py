import itertools,collections
F=list(itertools.product(range(3),repeat=6));V=[i for i,w in enumerate(F) if sum(bool(a) for a in w)==2];ix={x:i for i,x in enumerate(V)}
trans=[]
for sw in (0,1):
 for prm in itertools.permutations((3,4,5)):
  for signs in itertools.product((1,2),repeat=3):
   trans.append([1<<ix[sum(a*3**(5-j) for j,a in enumerate((F[x][0],F[x][2 if sw else 1],F[x][1 if sw else 2],*(F[x][k]*d%3 for k,d in zip(prm,signs)))))] for x in V])
rep=[];lookup={}
for l in open('/tmp/a373-puncture6-required-stars.txt'):
 v=list(map(int,l.split()));ids=[ix[x] for x in v];s=sum(1<<i for i in ids);rep.append((s,v))
 for g in trans:lookup[sum(g[i] for i in ids)]=s
assert len(rep)==5676 and len(lookup)==459286
C=set();hist=collections.Counter();maps={}
for s,v in rep:
 R=set()
 for x,y in itertools.combinations(v,2):
  a,b=F[x],F[y];common=[i for i in range(6) if a[i]==b[i] and a[i]]
  if len(common)!=1:continue
  j=common[0];i=next(k for k in range(6) if a[k] and k!=j);l=next(k for k in range(6) if b[k] and k!=j);assert i!=l
  perm=[j,i,l]+[k for k in range(6) if k not in (j,i,l)];sg=[a[j],a[i],b[l],1,1,1];r=0
  for z in v:
   zz=sum((F[z][k]*sg[p]%3)*3**(5-p) for p,k in enumerate(perm));r|=1<<ix[zz]
  R.add(lookup[r])
 assert len(R)>=1 and s in R
 q=min(R);C.add(q);maps[s]=q;hist[len(R)]+=1
assert len(C)==1458 and all(maps[q]==q for q in C)
with open('/tmp/a373-required-unmarked-stars.txt','w') as f:
 for q in sorted(C):
  v=[x for i,x in enumerate(V) if q>>i&1];assert len(v)==7 and 270 in v and 324 in v;f.write(' '.join(map(str,v))+'\n')
print(len(C),hist)
