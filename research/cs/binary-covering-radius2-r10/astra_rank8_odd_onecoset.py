from astra_rank8_radical import *
import json
x=json.load(open('astra-rank8-radical.json'))['live'];out=[];live=[]
for D,R,m,k,ys,ns in x:
 if D!=77:continue
 mi=next(t for t in odd(-1,8,D,True)if t[:2]==(R,m) and t[5]==k)
 n1,n3,n5=mi[2:5]
 for a in range(4):
  E,b,_=make(D,R,m,k,n1,n3,n5,ys,(a,))
  y=cert_group(E,b,4) if E.size else (None,-1)
  (out if y else live).append([D,R,m,k,ys,a,y[0] if y else None])
 print(D,R,m,k,ys,len(out),len(live),flush=True)
json.dump({'excluded':out,'live':live},open('astra-rank8-odd-onecoset.json','w'))
