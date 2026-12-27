import json
from astra_rank_bounds_cap16_rmweights import odd
def inv(seq,z):return sum(x*(-1)**((z&j).bit_count())for j,x in enumerate(seq))
def allowed(w):
 if not 0<=w<=512:return False
 w=min(w,512-w)
 return w==0 or (w%4==0 and w>=32 and (w>=64 or ((64-w)&(63-w))==0))
def prepare(t,a,b,c,n):
 D,R,m,n1,n3,n5,k,O2=t
 Y=[25]+[-7 if a>>(j-1)&1 else 5 if b>>(j-1)&1 else -3 if c>>(j-1)&1 else 1 for j in range(1,16)]
 if any(Y[1:].count(v)>z for v,z in zip((1,-3,5,-7),(n1,n3,n5,k))):return
 assert all(inv(Y,j)==8*n[j]for j in range(16))
 S=[int(y==-7)for y in Y];E=[202]+[2*y*y-24 for y in Y[1:]];Q=[int(y in(1,-7,25))for y in Y]
 if any(inv(E,j)%16 for j in range(16)):return
 el=202*400+16*sum(a*(2*a*a-24)*b for a,b in zip((1,-3,5,-7),(n1,n3,n5,k)))
 assert el%1024==0
 target=[63]+[64]*15
 for j in range(16):
  target+=[8*n[j]-int(j==0)*m,64*n[j]-int(j==0)*m*m,64*inv(S,j)-int(j==0)*k,inv(E,j)//16,64*inv(Q,j)-int(j==0)*R]
 target+=[821+D,202-2*D,D,1024*k-k*k,-112*k-m*k,74*k,1024*R-R*R,el//1024]
 def cols():
  for j in range(16):
   for l in range(-n[j],n[j]+1,2):
    for e in (0,1,2):
     if j and e==1:continue
     for v in range(-k,k+1,2):
      h=4*(2*l+1+v-8*e)
      if abs(h)>(R if j==0 else R-128)or (R+h)%2 or not all(allowed((R+s*h)//2)for s in(-1,1)):continue
      yield [int(i==j)for i in range(16)]+[x if i==j else 0 for i in range(16)for x in(l,l*l,v,e,h)]+[int(e==i)for i in range(3)]+[v*v,l*v,e*v,h*h,e*l]
 return target,cols()
data={}
for line in open('astra-rank6-D83-radical.out'):
 a,b,c,k,*n=map(int,line.split());data[a,b,c]=n
specs=[(83,)+t for t in odd(-1,6,83,True)]
expect={(t,a,b,c)for t in specs for (a,b,c),n in data.items()if prepare(t,a,b,c,n)}
d=json.load(open('astra-rank6-D83-radical-certs.json'));seen=set()
for t,a,b,c,y in d['excluded']:
 k=(tuple(t),a,b,c);assert k in expect and k not in seen;seen.add(k)
 rhs,cols=prepare(t,a,b,c,data[a,b,c])
 if y is None:assert next(cols,None)is None
 else:
  assert len(y)==len(rhs)and sum(a*b for a,b in zip(y,rhs))<0
  assert all(sum(a*b for a,b in zip(y,col))>=0 for col in cols)
for t,a,b,c,y in d['live']:
 k=(tuple(t),a,b,c);assert k in expect and k not in seen;seen.add(k)
 assert abs(t[2])>data[a,b,c][0]
assert seen==expect
print('PASS origin occupancy exclusions',len(d['live']))
print('PASS',len(seen),'D83 rank6 exact radical certificates')
