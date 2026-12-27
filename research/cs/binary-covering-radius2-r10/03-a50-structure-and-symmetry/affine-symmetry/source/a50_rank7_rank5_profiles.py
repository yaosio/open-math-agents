from itertools import combinations,combinations_with_replacement
from collections import Counter
from agent_signed_fourplanes_r8_cover import cover,dif
from agent_signed_fourplanes_r7_cover import can,sumset
X=(0,1,2,4,8,16,3,28);DX=dif(X);N=128
P=sorted({tuple(sorted((0,a,b,a^b)))for a,b in combinations(range(1,32),2)if not(DX&((1<<a)|(1<<b)|(1<<(a^b))))})
assert len(P)==6
allB=set()
for ps in combinations_with_replacement(P,4):
 S={0}
 for p in ps:
  for z in p:S|={x^z for x in S}
 if len(S)<16:continue
 s=0 if len(S)==32 else min(set(range(32))-S)
 B=tuple(sorted(tuple(p+(i<<5)for i in range(3)for p in ps[i])+tuple((p^s)+96 for p in ps[3])))
 D=dif(B)
 if any(all((b^d)in B for b in B)for d in range(1,N)if D>>d&1):continue
 allB.add(B)
out=[];hist=Counter()
for B in sorted(allB):
 D=dif(B);L=set();cover(B,[0],[x for x in range(1,N)if not(D>>x&1)],N,lambda T:L.add(can(T))or False,1000000)
 H=[T for T in L if sumset(T,X).bit_count()>=47]
 hist[len(H)]+=1
 if H:out.append((B,H))
print('actual profiles',len(allB),'compatible',len(out),'hist',hist)
with open('a50-rank7-rank5-profiles.in','w')as f:
 for B,H in out:print(*B,file=f)
import json
json.dump(out,open('a50-rank7-rank5-profiles.json','w'))
