from astra_rank8_radical import *
from itertools import product
from math import comb
x=json.load(open('astra-rank8-D71-nontrivial-blocks.json'))['live'];out=[];live=[];struct=[]
for t,i,ranks,dims,_ in x:
 D,R,m,k,ys,n=t
 n1,n3,n5=next(s[2:5]for s in odd(-1,8,D,True)if s[:2]==(R,m) and s[5]==k)
 if any(r==2 and ni==8 or r==2 and ni==10 and dim==4 for r,ni,dim in zip(ranks,n,dims)):
  struct.append([t,i,ranks,dims]);continue
 Tmass=(sum(comb(v,2)for v in n)-255-28)//2
 assert Tmass>=0
 # At most one rank2 size10 component; if it already exhausts all triples, T's transform is forced.
 small=[j for j,(r,ni,dim)in enumerate(zip(ranks,n,dims))if r==2 and ni==10 and dim==5]
 cols=[]
 for Y in product((1,-3,5,-7),repeat=4):
  X=[sum(sgn(j,l)*v for l,v in enumerate(Y))//2 for j in range(4)]
  if any(abs(w)>ni or w%4!=ni%4 or (dim==8 and abs(w)==ni) for w,ni,dim in zip(X,n,dims)):continue
  EU=sum(2*v*v-24 for v in Y)//4
  for p in (-28,-4,4,28):
   if (EU-p)%2:continue
   T=(EU-p)//2
   if abs(T)>Tmass or T%2!=Tmass%2:continue
   if small and Tmass==7 and T!=(7 if abs(X[small[0]])in(6,10)else -1):continue
   col=[1]+[Y.count(a)for a in(1,-3,5,-7)]+[w*w for w in X]+[int(abs(w)==ni)for w,ni in zip(X,n)]
   for j,(ni,r,dim)in enumerate(zip(n,ranks,dims)):
    if ni==r+2 and dim==r:
     col += [int(abs(X[j])==v)for v in range(ni%4,ni,4)]
   col += [int(abs(p)==28),p,T,T*T,p*T]
   cols.append(col)
 b=[255]+[v-ys.count(j)for v,j in zip((n1,n3,n5,k),(1,-3,5,-7))]+[256*v-v*v for v in n]+[(1<<(8-dim))-1 for dim in dims]
 for ni,r,dim in zip(n,ranks,dims):
  if ni==r+2 and dim==r:
   for v in range(ni%4,ni,4):
    b += [(sum(comb(ni,j)for j in range(0,ni+1,2)if abs(ni-2*j)==v)//2)*(1<<(8-dim))]
 b += [3,-28,-Tmass,256*Tmass-Tmass*Tmass,-28*Tmass]
 y=cert_group(np.array(cols).T,b,1)if cols else (None,-1)
 (out if y else live).append([t,i,ranks,dims,y[0]if y else None])
print('structural exclusions',len(struct),'dual exclusions',len(out),'live',len(live),flush=True)
json.dump({'structural':struct,'excluded':out,'live':live},open('astra-rank8-D71-final-fourier.json','w'))
