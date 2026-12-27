from astra_rank8_radical import *
from itertools import product
from math import ceil,log2
x=json.load(open('astra-rank8-D71-cosets.json'))['live'];ex=[];live=[];tot=0
for t,i,rs in (a for a in x if a[1]):
 D,R,m,k,ys,n=t
 n1,n3,n5=next(v[2:5]for v in odd(-1,8,D,True)if v[:2]==(R,m) and v[5]==k)
 for ranks in rs:
  ds=[list(range(max(r,(ni-1).bit_length()),min(8,(ni+r)//2-1,ni-2)+1)) if ni else [0] for ni,r in zip(n,ranks)]
  for dims in product(*ds):
   cols=[]
   for Y in product((1,-3,5,-7),repeat=4):
    X=[sum(sgn(j,l)*v for l,v in enumerate(Y))//2 for j in range(4)]
    if any(abs(w)>ni or w%4!=ni%4 or (dim==8 and abs(w)==ni) or (ni==r+2 and dim==r and abs(w) not in {abs(ni-4*j)for j in range(ni//2+1)}) for w,ni,r,dim in zip(X,n,ranks,dims)):continue
    col=[1]+[Y.count(a)for a in(1,-3,5,-7)]+[w*w for w in X]+[int(abs(w)==ni)for w,ni in zip(X,n)]
    for j,(ni,r,dim)in enumerate(zip(n,ranks,dims)):
     if ni==r+2 and dim==r:
      col += [int(abs(X[j])==v) for v in range(ni%4,ni,4)]
    cols.append(col)
   b=[255]+[v-ys.count(j)for v,j in zip((n1,n3,n5,k),(1,-3,5,-7))]+[256*v-v*v for v in n]+[(1<<(8-dim))-1 for dim in dims]
   for ni,r,dim in zip(n,ranks,dims):
    if ni==r+2 and dim==r:
     for v in range(ni%4,ni,4):
      from math import comb
      b += [(sum(comb(ni,j)for j in range(0,ni+1,2) if abs(ni-2*j)==v)//2)*(1<<(8-dim))]
   y=cert_group(np.array(cols).T,b,1)if cols else (None,-1)
   tot+=1
   (ex if y else live).append([t,i,ranks,dims,y[0]if y else None])
 print('t',t[:5],i,'tot',tot,'bad',len(ex),'live',len(live),flush=True)
json.dump({'excluded':ex,'live':live},open('astra-rank8-D71-nontrivial-blocks.json','w'))
