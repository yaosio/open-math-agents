from astra_rank2_cap3_strict import rmweight
from astra_robust_farkas import cert_group
from astra_rank_bounds_cap16_rmweights import odd
import numpy as np,json
from collections import Counter
R=256;m=1;D=101;n7=7
row=next(x for x in odd(-1,2,101,True)if x[0]==R)
_,_,n1,n3,n5,_,_=row
EL=(202*100+sum(4*t*(2*t*t-24)*n for t,n in [(1,n1),(-3,n3),(5,n5),(-7,n7)]))//1024
CODES=json.load(open('astra-S7-even-codes.json'))
MAPS=json.load(open('astra-S7-map-orbits.json'))
def check(ci,u1,u2,neg):
 C=CODES[ci]['C'];images=(0,u1,u2,u1^u2);H=set(images);reps=sorted({min(p^x for x in H)for p in C});ncos=256//len(reps)
 # group counts (special zero coset, then ordinary) + S character totals + A,T, three exact U directions, energy, EL + 9 Boolean cross/autocorr.
 cols=[];G=len(reps)+1;sz=G+14+7+9
 for group,p in enumerate([0]+reps):
  special=group==0
  for A in range(16):
   ac=A.bit_count()
   if special and ac-2*(A>>neg&1)!=m:continue
   pairs=[sum((A>>i&1)*(A>>(i^u)&1)for i in range(4))//2 for u in (1,2,3)]
   for Q in range(16):
    if special and Q&1:continue
    vec=[0]*sz;vec[group]=1
    base=G+14;vec[base]=ac;vec[base+1]=Q.bit_count()
    vec[base+2:base+5]=[n-2*(Q>>u&1)*int(special)for n,u in zip(pairs,(1,2,3))]
    HH=[];LL=[];TT=[];VV=[];ok=True
    for u in range(4):
     t=(Q>>u)&1;l=ac-2*(A>>(u^neg)&1);j=p^images[u]
     for v in range(7):
      chi=1-2*(j>>v&1);vec[G+2*v]+=chi*l;vec[G+2*v+1]+=chi*t
     V=7-2*j.bit_count()
     if special and u==0:HH.append(R);LL.append(l);TT.append(t);VV.append(V);continue
     h=32*l+4*(1+V)-64*t
     if abs(h)>R or (R+h)%2 or not rmweight((R+h)//2,9,3)or not rmweight((R-h)//2,9,3):ok=False;break
     vec[base+5]+=h*h;vec[base+6]+=2*t*l;HH.append(h);LL.append(l);TT.append(t);VV.append(V)
    if not ok:continue
    for h in (1,2,3):
     aa=sum(HH[u]*HH[u^h]for u in range(4))
     bb=sum(HH[u]*LL[u^h]for u in range(4))
     cc=sum(HH[u]*2*TT[u^h]for u in range(4))
     if special:
      aa-=1024*HH[h];bb-=4*HH[h]-32*VV[h]+96;cc-= -22*HH[h]+96*VV[h]+224
     vec[base+7+3*(h-1):base+10+3*(h-1)]=[aa,bb,cc]
    cols.append(vec)
 if not cols:return 'empty',None
 b=[1]+[ncos-int(p==0)for p in reps]+[-28,37]*7+[50,101,1,1,1,1024*R-R*R,EL]+[0]*9
 cols=sorted(set(tuple(c)for c in cols));E=np.array(cols,dtype=np.int64).T
 y=cert_group(E,b,len(reps)+1)
 if y:return 'cert',{'code':ci,'map':[u1,u2,neg],'columns':cols,'b':b,'y':y[0],'rhs':y[1]}
 return 'open',None
certs=[]
for ci,maps in enumerate(MAPS):
 bad=Counter();live=[]
 for u,v,n in maps:
  status,c=check(ci,u,v,n);bad[status]+=1
  if c:certs.append(c)
  if status=='open':live.append((u,v,n))
 print(ci,bad,'live',live,flush=True)
json.dump(certs,open('astra-R256-cosets-robust-certs.json','w'))
