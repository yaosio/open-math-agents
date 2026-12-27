import json,collections,itertools,time
from agent_signed_fourplanes_r7_cover import sumset
from agent_signed_fourplanes_r8_cover import dif
X=(0,1,2,4,8,9,10,12);DX=dif(X);MASK=(1<<128)-2
H=collections.Counter();out=[];start=time.monotonic()
for id,(T,L)in enumerate(json.load(open('a50-rank7-rank4-nonflat.json'))):
 L=list(map(tuple,L));loss=[64-sumset(X,C).bit_count()for C in L];D=[dif(C)for C in L];D0=dif(T)|DX
 # A four-base completion: all six pair losses≤17, total≤49
 adj=[{}for _ in L]
 for i,j in itertools.combinations(range(len(L)),2):
  l=64-sumset(L[i],L[j]).bit_count()
  if l<=17:adj[i][j]=l;adj[j][i]=l
 H['profiles']+=1;triples=[];nt=0
 for i in range(len(L)):
  for j,e in adj[i].items():
   if j<=i:continue
   if loss[i]+loss[j]+e>49:continue
   for k in adj[i].keys()&adj[j].keys():
    if k<=j:continue
    total=loss[i]+loss[j]+loss[k]+e+adj[i][k]+adj[j][k]
    if total>49:continue
    H['triangles']+=1;nt+=1
    miss=MASK&~(D0|D[i]|D[j]|D[k])
    if miss.bit_count()>17:continue
    H['internal']+=1
    triples.append([i,j,k,total,miss.bit_count()])
 if nt:H['profiles_tri']+=1
 if triples:
  H['profiles_int']+=1;out.append((id,triples))
print(H,'sec',round(time.monotonic()-start,3))
json.dump(out,open('a50-rank7-rank4-base-quartets.json','w'))
