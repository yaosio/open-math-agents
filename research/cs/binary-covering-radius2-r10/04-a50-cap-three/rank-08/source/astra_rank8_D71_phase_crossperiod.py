from astra_rank8_radical import *
from astra_rank8_D71_phase_profiles import profiles,polars
from itertools import product
from math import comb
x=json.load(open('astra-rank8-D71-phase-lp.json'))['live'];out=[];live=[];pre=0
for t,i,ranks,dims,target,_ in x:
 D,R,m,k,ys,n=t;n1,n3,n5=next(s[2:5]for s in odd(-1,8,D,True)if s[:2]==(R,m) and s[5]==k)
 Tmass=(sum(comb(v,2)for v in n)-255-28)//2
 cols=[];groups=[]
 for Y in product((1,-3,5,-7),repeat=4):
  X=[sum(sgn(j,l)*v for l,v in enumerate(Y))//2 for j in range(4)]
  if any(abs(w)>ni or w%4!=ni%4 or (dim==8 and abs(w)==ni)for w,ni,dim in zip(X,n,dims)):continue
  Z=[((ni-w)//4)&1 for w,ni in zip(X,n)]
  assert sum(Z)%2==0
  z=sum(v<<j for j,v in enumerate(Z[:3]))
  EU=sum(2*v*v-24 for v in Y)//4
  for p in (-28,-4,4,28):
   if (EU-p)%2:continue
   T=(EU-p)//2
   if abs(T)>Tmass or T%2!=Tmass%2:continue
   if (abs(X[2])==8)!=(abs(p)==28):continue
   F2=sum(sgn(i,j)*(2*v*v-24)for j,v in enumerate(Y))//4
   if F2 not in (0,16,-16) or abs(p)==28 and F2:continue
   group=z+8*int(abs(p)==4)
   col=[int(j==group)for j in range(16)]+[Y.count(a)for a in(1,-3,5,-7)]+[w*w for w in X]+[int(abs(w)==ni)for w,ni in zip(X,n)]
   for j,(ni,r,dim)in enumerate(zip(n,ranks,dims)):
    if ni==r+2 and dim==r:col += [int(abs(X[j])==v)for v in range(ni%4,ni,4)]
   col += [p,T,T*T,p*T,int(abs(F2)==16)]
   groups.append(group);cols.append(col)
 b=[v-ys.count(j)for v,j in zip((n1,n3,n5,k),(1,-3,5,-7))]+[256*v-v*v for v in n]+[(1<<(8-dim))-1 for dim in dims]
 for ni,r,dim in zip(n,ranks,dims):
  if ni==r+2 and dim==r:
   for v in range(ni%4,ni,4):b += [(sum(comb(ni,j)for j in range(0,ni+1,2)if abs(ni-2*j)==v)//2)*(1<<(8-dim))]
 b += [-28,-Tmass,256*Tmass-Tmass*Tmass,-28*Tmass,28]
 ps=profiles(*polars(n,ranks))
 for j,(big,small)in enumerate(ps):
  if j!=target:continue
  count=list(big)+list(small)
  ids=[k for k,g in enumerate(groups)if count[g]]
  if any(count[g] and g not in groups for g in range(16)):pre+=1;continue
  E=np.array([cols[k]for k in ids],dtype=np.int64).T
  y=cert_group(E,count+b,16)
  (out if y else live).append([t,i,ranks,dims,j,y[0]if y else None])
 print(t[:5],i,'profiles',len(ps),'pre',pre,'dual',len(out),'live',len(live),flush=True)
json.dump({'pre':pre,'excluded':out,'live':live},open('astra-rank8-D71-phase-crossperiod.json','w'))
