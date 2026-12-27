from astra_rank8_radical import *
from astra_robust_farkas import cert_group
import json
out=[];live=[];surv=[]
for t in json.load(open('astra-rank8-radical.json'))['live']:
 D,R,m,k,ys,n=t
 if D!=74:continue
 ms=[mask for mask in range(16)if mask.bit_count()%2 and all((v>=10 if mask>>j&1 else v==0 or v>=14)for j,v in enumerate(n))]
 if not ms:continue
 n1,n3,n5=next(s[2:5]for s in odd(-1,8,D,True)if s[:2]==(R,m) and s[5]==k)
 E,b,_=make(D,R,m,k,n1,n3,n5,ys,(0,))
 y=cert_group(E,b,4)if E.size else (None,-1)
 if y:out.append([t,y[0]])
 else:live.append(t);surv.append([t[:5],n,ms])
print('D74',len(out),len(live),'surv',surv,flush=True)
json.dump({'excluded':out,'live':live},open('astra-rank8-D74-onecoset.json','w'))
json.dump(surv,open('astra-rank8-D74-final-survivors.json','w'))
