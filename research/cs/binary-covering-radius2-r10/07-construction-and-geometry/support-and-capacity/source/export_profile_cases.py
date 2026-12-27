from quotient_support_orbits import canon
from quotient_profile_orbits import stab
from itertools import combinations
from pathlib import Path
D=Path(__file__).parent/'profilecases';D.mkdir(exist_ok=True)
for n in range(6,17):
 if n>11:break
 for i,(S,orbit_size)in enumerate(canon(n)[0]):
  P=stab(S)
  # choose highest unique-pair degree first, then strongest individual pair involvement.
  E=[[(a,b)for a,b in combinations(range(n),2)if S[a]^S[b]==d]for d in range(1,16)]
  deg=[sum(i in e[0]for e in E if len(e)==1)for i in range(n)]
  ord=sorted(range(n),key=lambda i:-deg[i]);S2=[S[i]for i in ord];ind={x:i for i,x in enumerate(ord)};P2=[tuple(ind[p[i]] for i in ord)for p in P]
  with open(D/f'{n}-{i}.txt','w')as f:
   print(n,len(P2),file=f);print(*S2,file=f)
   for p in P2:print(*p,file=f)
