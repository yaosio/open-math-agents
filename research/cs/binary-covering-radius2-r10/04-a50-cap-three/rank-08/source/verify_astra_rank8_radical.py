"""Independent exact arithmetic replay for cap3 rank8 zero-XOR radical restrictions.
No floating arithmetic, LP or original search used."""
import json,itertools,collections
from astra_rank_bounds_cap16_rmweights import odd
def sign(x,j): return (-1)**((x&j).bit_count())
def inv(seq,z):return sum(t*sign(z,j)for j,t in enumerate(seq))
def allowed_weight(w):
 if not 0<=w<=512:return False
 w=min(w,512-w)
 return not w or (w%4==0 and w>=32 and (w>=64 or (64-w)&(63-w)==0))
spec={(D,R,m,k):(n1,n3,n5) for D in range(2,102,3) for R,m,n1,n3,n5,k,_ in odd(-1,8,D,True)}
def prep(t,allow=None):
 D,R,m,k,ys=t[:5]; a,b,c=spec[D,R,m,k]
 w=[50]+[2*x for x in ys]; s=[0]+[int(x==-7)for x in ys]; e=[202]+[2*x*x-24 for x in ys]; r=[1]+[int(x in (1,-7))for x in ys]
 if sum(s)>k or any(inv(w,j)%4 or inv(w,j)<0 for j in range(4)):return
 n=[inv(w,j)//4 for j in range(4)]
 assert sum(n)==50
 el=202*800+32*sum(y*(2*y*y-24)*z for y,z in zip((1,-3,5,-7),(a,b,c,k)))
 assert el%1024==0
 target=[255,256,256,256]
 for j in range(4):
  assert inv(e,j)%4==0
  target.extend((16*n[j]-int(j==0)*m,256*n[j]-int(j==0)*m*m,256*inv(s,j)-int(j==0)*k,inv(e,j)//4,256*inv(r,j)-int(j==0)*R))
 target.extend((821+D,202-2*D,D,1024*k-k*k,-224*k-m*k,74*k,1024*R-R*R,el//1024))
 def patterns():
  for z in range(4):
   for l in range(-n[z],n[z]+1,2):
    for ev in range(3):
     if ev==1 and allow is not None and z not in allow:continue
     for v in range(-k,k+1,2):
      h=4*(l+1+v-8*ev)
      if abs(h)>(R if z==0 else R-184) or (R+h)%2 or not all(allowed_weight((R+sg*h)//2)for sg in(-1,1)):continue
      yield [int(j==z)for j in range(4)]+[x if j==z else 0 for j in range(4)for x in (l,l*l,v,ev,h)]+[int(ev==j)for j in range(3)]+[v*v,l*v,ev*v,h*h,ev*l]
 return target,patterns(),n
def check(t,y,allow=None):
 rhs,cols,n=prep(t,allow)
 if y is None:
  assert next(cols,None) is None
 else:
  assert len(y)==len(rhs) and sum(a*b for a,b in zip(y,rhs))<0
  assert all(sum(a*b for a,b in zip(y,c))>=0 for c in cols)
 return n
def key(t):return tuple(t[:4])+tuple(t[4])
data=json.load(open('astra-rank8-radical.json'));seen=set()
for t in data['excluded']:
 check(t,t[-1]);assert key(t)not in seen;seen.add(key(t))
for t in data['live']:
 p=prep(t);assert p and p[-1]==t[-1];assert key(t)not in seen;seen.add(key(t))
expected={key((*s,list(ys))) for s in spec for ys in itertools.combinations_with_replacement((-7,-3,1,5),3) if prep((*s,list(ys)))}
assert seen==expected
print('PASS radical cells',len(seen),'excluded',len(data['excluded']))
data2=json.load(open('astra-rank8-odd-onecoset.json'));seen2=set()
for t in data2['excluded']:
 check(t,t[-1],(t[5],));v=key(t)+(t[5],);assert v not in seen2;seen2.add(v)
for t in data2['live']:
 assert prep(t,(t[5],));v=key(t)+(t[5],);assert v not in seen2;seen2.add(v)
assert seen2=={key(t)+(i,)for t in data['live']if t[0]==77 for i in range(4)}
print('PASS onecoset cells',len(seen2),'excluded',len(data2['excluded']))
# independent wedge map on 8 dimensions: verify kernel B and Gamma2(B) not image.
pairs=[sum(1<<i for i in v)for v in itertools.combinations(range(8),2)]
fours=[sum(1<<i for i in v)for v in itertools.combinations(range(8),4)]
beta=[3<<(2*i)for i in range(4)]
wedge=lambda x:sum(1<<fours.index(x|b)for b in beta if not x&b)
cols=[wedge(x)for x in pairs]
piv={}
def eliminate(a):
 while a and a.bit_length() in piv:a^=piv[a.bit_length()]
 return a
for a in cols:
 a=eliminate(a)
 if a:piv[a.bit_length()]=a
assert len(piv)==27
assert not __import__('functools').reduce(int.__xor__,[wedge(b)for b in beta])
gamma=sum(1<<fours.index(a|b)for a,b in itertools.combinations(beta,2))
assert eliminate(gamma)
# wedge B from degree 1 is injective (distinct monomial containing unmatched single).
print('PASS exterior-algebra kernel and image')
surv=[]
for t in data2['live']:
 if t[5]!=0:continue
 n=prep(t)[-1]
 ms=[m for m in range(16)if m.bit_count()%2 and all((x>=10 if (m>>j)&1 else x==0 or x>=14)for j,x in enumerate(n))]
 if ms:surv.append([t[:5],n,ms])
print('D77 surviving spectral+radical cases',len(surv),'spectra',len({tuple(t[0][:4])for t in surv}),'occupancy types',collections.Counter(tuple(sorted(t[1]))for t in surv))
json.dump(surv,open('astra-rank8-D77-final-survivors.json','w'))
d3=json.load(open('astra-rank8-D77-block-spectra.json')); assert not d3['live']
expected3={(tuple(t[0][:4])+tuple(t[0][4]),tuple(t[1]),mask)for t in surv for mask in t[2]}
seen3=set()
for t,n,mask,y in d3['excluded']:
 D,R,m,k,ys=t
 a,b,c=spec[D,R,m,k]
 counts=[a,b,c,k]
 vals=(1,-3,5,-7)
 target=[255]+[v-ys.count(q)for v,q in zip(counts,vals)]+[256*j-j*j for j in n]+[45 for j in n if j==10]
 assert sum(target[1:5])==1020
 assert len(y)==len(target) and sum(a*b for a,b in zip(y,target))<0
 cols=0
 for yy in itertools.product(vals,repeat=4):
  xx=[inv(yy,j)//2 for j in range(4)]
  assert all(inv(yy,j)%2==0 for j in range(4))
  if any(abs(x)>j or (x-j)%4 or ((mask>>i)&1 and abs(x)==j) or (j==10 and abs(x) not in (2,6)) for i,(j,x) in enumerate(zip(n,xx))):continue
  col=[1]+[yy.count(v)for v in vals]+[x*x for x in xx]+[int(abs(x)==6)for x,j in zip(xx,n)if j==10]
  assert sum(a*b for a,b in zip(y,col))>=0
  cols+=1
 assert cols
 kk=(tuple(t[:4])+tuple(ys),tuple(n),mask)
 assert kk in expected3 and kk not in seen3
 seen3.add(kk)
assert seen3==expected3
print('PASS all D77 final block spectra',len(seen3),'exact duals; D77 eliminated')
