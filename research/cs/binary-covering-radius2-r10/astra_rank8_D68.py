from astra_rank8_radical_pcounts import *
from astra_robust_farkas import cert_group
import json
def assigns(n,i,rs):
 p=[(0,i),tuple(k for k in range(1,4)if k!=i)];out=set()
 for a,b in ((p[0],p[1]),(p[1],p[0])):
  for r in (0,8):
   if any(not(n[j]==0 or n[j]>=14)if r==0 else n[j]<10 for j in a):continue
   for r1,r2 in rs:
    if n[b[0]]<r1+2 or n[b[1]]<r2+2:continue
    if (r1==2 and n[b[0]]<=8)or(r2==2 and n[b[1]]<=8):continue
    rr=[0]*4
    for j in a:rr[j]=r
    rr[b[0]]=r1;rr[b[1]]=r2
    out.add(tuple(rr))
 return sorted(out)
out=[];live=[];surv=[]
for t in json.load(open('astra-rank8-radical.json'))['live']:
 D,R,m,k,ys,n=t
 if D!=68:continue
 n1,n3,n5=next(s[2:5]for s in odd(-1,8,D,True)if s[:2]==(R,m) and s[5]==k)
 ms=[mask for mask in range(16)if mask.bit_count()%2 and all((v>=10 if mask>>j&1 else v==0 or v>=14)for j,v in enumerate(n))]
 if ms:
  s=[66,0,0,0];E,b,_=make(D,R,m,k,n1,n3,n5,ys,(0,),s)
  y=cert_group(E,b,4)if E.size else(None,-1)
  if y:out.append([t,0,0,66,y[0]])
  else:live.append([t,0,0,66,ms]);surv.append([t[:5],n,ms])
 for i in range(1,4):
  for kind in (60,66):
   ass=assigns(n,i,[(2,6),(6,2)]if kind==60 else [(4,4),(8,8)])
   if not ass:continue
   for p0 in ((28,32,34)if kind==60 else (30,)):
    s=[p0,0,0,0];s[i]=66-p0
    E,b,_=make(D,R,m,k,n1,n3,n5,ys,(0,i),s)
    y=cert_group(E,b,4)if E.size else (None,-1)
    if y:out.append([t,i,kind,p0,y[0]])
    else:live.append([t,i,kind,p0,ass])
print('excluded',len(out),'live',len(live),'trivial',len(surv))
json.dump({'excluded':out,'live':live},open('astra-rank8-D68-cosets.json','w'))
json.dump(surv,open('astra-rank8-D68-final-survivors.json','w'))
