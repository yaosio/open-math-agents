from astra_rank_bounds_cap16_rmweights import odd,rmweight
from astra_robust_farkas import cert_group
from itertools import combinations_with_replacement
from collections import Counter
import numpy as np,json
sgn=lambda x,y:1-2*((x&y).bit_count()%2)
def make(D,R,m,n7,n1,n3,n5,ys,pallowed=None,pcounts=None):
 W=[50]+[2*y for y in ys]; S=[0]+[int(y==-7)for y in ys]; E=[202]+[2*y*y-24 for y in ys]; RR=[1]+[int(abs(y)in(1,7))for y in ys]
 ns=[sum(w*sgn(i,j)for j,w in enumerate(W))//4 for i in range(4)]
 if min(ns)<0 or any(sum(w*sgn(i,j)for j,w in enumerate(W))%4 for i in range(4)):return
 if sum(S)>n7:return
 # Fourier inversion over K's four characters: sums of L,V,e,H in each U-coset.
 def inv(x,i):return sum(v*sgn(i,j)for j,v in enumerate(x))
 el=(202*16*50+sum(32*t*(2*t*t-24)*n for t,n in [(1,n1),(-3,n3),(5,n5),(-7,n7)]))//1024
 b=[256-int(i==0) for i in range(4)]
 for i,n in enumerate(ns):
  b += [16*n-(m if i==0 else 0),256*n-(m*m if i==0 else 0),256*inv(S,i)-(n7 if i==0 else 0),inv(E,i)//4,256*inv(RR,i)-(R if i==0 else 0)]
 b += [821+D,202-2*D,D,1024*n7-n7*n7,-224*n7-m*n7,74*n7,1024*R-R*R,el]
 if pcounts is not None:b+=list(pcounts)
 cols=[]
 for i,n in enumerate(ns):
  for v in range(-n7,n7+1,2):
   for L in range(-n,n+1,2):
    for e in range(3):
     if e==1 and pallowed is not None and i not in pallowed:continue
     h=4*L+4*(1+v)-32*e
     if abs(h)>(R if i==0 else R-184) or not rmweight((R+h)//2,9,4) or not rmweight((R-h)//2,9,4):continue
     if (R+h)%2:continue
     c=[int(j==i)for j in range(4)]+[0]*20
     c[4+5*i:9+5*i]=[L,L*L,v,e,h]
     c += [int(e==0),int(e==1),int(e==2),v*v,L*v,e*v,h*h,e*L]
     if pcounts is not None:c += [int(i==j and e==1)for j in range(4)]
     cols.append(c)
 return np.array(cols,dtype=np.int64).T,b,ns
if __name__=='__main__':
 out=[];live=[];bad=0;tot=0
 for D in range(2,102,3):
  for R,m,n1,n3,n5,n7,O2 in odd(-1,8,D,True):
   for ys in combinations_with_replacement((-7,-3,1,5),3):
    a=make(D,R,m,n7,n1,n3,n5,ys)
    if a is None:continue
    tot+=1;E,b,ns=a
    if not E.size:
     bad+=1;out.append([D,R,m,n7,list(ys),None]);continue
    y=cert_group(E,b,4)
    if y:
     bad+=1;out.append([D,R,m,n7,list(ys),y[0]])
    else:live.append([D,R,m,n7,list(ys),ns])
   print(D,R,m,n7,'total',tot,'bad',bad,'live',len(live),flush=True)
 json.dump({'excluded':out,'live':live},open('astra-rank8-radical.json','w'))
