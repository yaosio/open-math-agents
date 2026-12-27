from astra_rank8_radical_pcounts import *
from astra_robust_farkas import cert_group
import json
out=[];live=[];surv=[]
for t in json.load(open('astra-rank8-radical.json'))['live']:
 D,R,m,k,ys,n=t
 if D!=71:continue
 n1,n3,n5=next(s[2:5]for s in odd(-1,8,D,True)if s[:2]==(R,m) and s[5]==k)
 ms=[mask for mask in range(16)if mask.bit_count()%2 and all((v>=10 if mask>>j&1 else v==0 or v>=14)for j,v in enumerate(n))]
 if ms:
  E,b,_=make(D,R,m,k,n1=n1,n3=n3,n5=n5,ys=ys,pallowed=(0,),pcounts=(60,0,0,0))
  y=cert_group(E,b,4)if E.size else (None,-1)
  if y:out.append([t,0,y[0]])
  else:live.append([t,0]);surv.append([t[:5],n,ms])
 for i in range(1,4):
  # Nontrivial branch: exactly one zero/B pair, other pair has rank2 and rank6.
  # A rank2 cell requires n>=4; rank6 n>=8; zero cells n=0 or>=14; B n>=10.
  # Which pair is the equal one? Quotient r=i determines the two pairs.
  pairs=[(0,i),tuple(j for j in range(1,4)if j!=i)]
  assignments=[]
  for j in range(2):
   a,b0=pairs[j];c,d=pairs[1-j]
   for rank in (0,8):
    if any((n[x] not in (0,) and n[x]<14 if rank==0 else n[x]<10) for x in (a,b0)):continue
    for r in (2,6):
     if n[c]<r+2 or n[d]<8-r+2:continue
     # rank2 cell cannot size4? size4 plane allowed m2 yes.
     ranks=[0]*4;ranks[a]=ranks[b0]=rank;ranks[c]=r;ranks[d]=8-r
     assignments.append(ranks)
  if not assignments:continue
  p=[28,0,0,0];p[i]=32
  E,b,_=make(D,R,m,k,n1,n3,n5,ys,(0,i),p)
  y=cert_group(E,b,4)if E.size else (None,-1)
  if y:out.append([t,i,y[0]])
  else:live.append([t,i,assignments])
print('D71 excluded',len(out),'live',len(live),'trivial',len(surv),flush=True)
json.dump({'excluded':out,'live':live},open('astra-rank8-D71-cosets.json','w'))
json.dump(surv,open('astra-rank8-D71-final-survivors.json','w'))
