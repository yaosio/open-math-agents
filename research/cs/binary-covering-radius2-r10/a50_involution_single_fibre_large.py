from itertools import combinations
from collections import Counter
import json
def t(M,g):return sum(1<<g[x] for x in range(16) if M>>x&1)
gen=[[x^(1<<j)for x in range(16)]for j in range(4)]
# coordinate permutations and elementary shears generate GL4
gen += [[x^(((x>>j^x>>(j+1))&1)*((1<<j)|(1<<(j+1))))for x in range(16)]for j in range(3)]
gen += [[x^((x>>j&1)<<k)for x in range(16)]for j in range(4)for k in range(4)if j!=k]
records=[]
for m in range(6,10):
 H={sum(1<<x for x in T)for T in combinations(range(16),m)}
 core=[]
 for B in sorted(H):
  if B not in H:continue
  H.remove(B);Q=[B]
  for x in Q:
   for g in gen:
    w=t(x,g)
    if w in H:H.remove(w);Q.append(w)
  bas=[x for x in range(16)if B>>x&1];bas=sorted(2*(x^bas[0])for x in bas);assert bas[0]==0
  core.append((bas,len(Q)))
 print('core size',m,'classes',len(core),'orbit mass',sum(x[1]for x in core))
 for k,(B,mass) in enumerate(core):
  allowed={x^y^z for i,x in enumerate(B)for y in B[:i]for z in (0,1)}
  S=set()
  for u in range(2,32,2):
   avail=sorted(x for x in allowed if (u&x).bit_count()%2==0)
   for M in combinations(avail,m+5):S.add(M)
  R=[]
  for M in sorted(S):
   Y=[1]*m+[x for x in range(2,32)if x not in M];assert len(Y)==25
   c=Counter(a^b for i,a in enumerate(Y)for b in Y[:i])
   if min(c[d]for d in range(1,32))>=8:R.append(Y)
  print(m,k,'base',B,'profiles',len(S),'capacity',len(R))
  if R:
   name=f'a50-invol5-fibre{m}-{k}'
   with open(name+'-stage0.in','w')as f:
    for Y in R:print(*(v for y in Y for v in (y,0)),file=f)
   records.append(dict(m=m,k=k,base=B,name=name,profiles=len(R)))
json.dump(records,open('a50-invol5-fibre-large-records.json','w'))
