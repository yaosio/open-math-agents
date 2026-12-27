from verify_astra_rank8_radical import *
from math import comb
# All first-stage spectral/radical cases, split into trivial and equality cases.
def possibilities(t,i):
 n=t[-1]
 if not i:return [mask for mask in range(16)if mask.bit_count()%2 and all((v>=10 if mask>>j&1 else v==0 or v>=14)for j,v in enumerate(n))]
 pair0=(0,i);pair1=tuple(j for j in range(1,4)if j!=i)
 ans=[]
 for same,other in ((pair0,pair1),(pair1,pair0)):
  for r in (0,8):
   if any(not(n[z]==0 or n[z]>=14)if r==0 else n[z]<10 for z in same):continue
   for rr in (2,6):
    if any(n[z]<q+2 for z,q in zip(other,(rr,8-rr))):continue
    a=[0]*4
    for z in same:a[z]=r
    for z,q in zip(other,(rr,8-rr)):a[z]=q
    ans.append(a)
 return ans
# Reconstruct each p-count col independently; prep's generated list stores point group and e indicators.
def check_counts(t,i,y):
 allow=(0,i)if i else (0,); b,cols,n=prep(t,allow)
 p=[60,0,0,0]if i==0 else [28,0,0,0]
 if i:p[i]=32
 b+=p
 def full():
  for c in cols:
   # each local column's e==1 is row25, group indicator rows0:4
   assert sum(c[:4])==1
   yield c+[c[25]*j for j in c[:4]]
 if y is None:assert next(full(),None)is None
 else:
  assert len(y)==len(b) and sum(a*z for a,z in zip(y,b))<0
  assert all(sum(a*z for a,z in zip(y,c))>=0 for c in full())
d=json.load(open('astra-rank8-D71-cosets.json'));expected={(key(t),i):possibilities(t,i)for t in data['live']if t[0]==71 for i in range(4)if possibilities(t,i)}
seen=set();triv=[];non=[]
for t,i,y in d['excluded']:
 check_counts(t,i,y);k=(key(t),i);assert k in expected and k not in seen;seen.add(k)
for item in d['live']:
 t,i=item[:2];k=(key(t),i);assert k in expected and k not in seen;seen.add(k)
 if i:assert sorted(item[2])==sorted(expected[k]);non.append(item)
 else:triv.append([t[:5],t[-1],expected[k]])
assert seen==set(expected)
print('PASS D71 initial',len(seen),'excluded',len(d['excluded']))
# Implement independent common block pattern reconstruction.
from functools import cache
@cache
def patterns(n0,r0,d0):
 n=list(n0);ranks=list(r0);dims=list(d0);A=[]
 for Y in itertools.product((1,-3,5,-7),repeat=4):
  X=[inv(Y,j)//2 for j in range(4)]
  if any(abs(w)>ni or w%4!=ni%4 or dim==8 and abs(w)==ni for w,ni,dim in zip(X,n,dims)):continue
  if any(ni==r+2 and dim==r and abs(w)not in {abs(ni-4*j)for j in range(ni//2+1)}for w,ni,r,dim in zip(X,n,ranks,dims)):continue
  c=[1]+[Y.count(q)for q in(1,-3,5,-7)]+[w*w for w in X]+[int(abs(w)==ni)for w,ni in zip(X,n)]
  for j,(ni,r,dim)in enumerate(zip(n,ranks,dims)):
   if ni==r+2 and dim==r:c.extend(int(abs(X[j])==v)for v in range(ni%4,ni,4))
  A.append((Y,X,c))
 return A
def target(t,ranks,dims):
 D,R,m,k,ys,n=t; a,b,c=spec[D,R,m,k]
 b=[255]+[v-ys.count(j)for j,v in zip((1,-3,5,-7),(a,b,c,k))]+[256*v-v*v for v in n]+[(1<<(8-dim))-1 for dim in dims]
 for ni,r,dim in zip(n,ranks,dims):
  if ni==r+2 and dim==r:
   b += [sum(comb(ni,j)for j in range(0,ni+1,2)if abs(ni-2*j)==v)*(1<<(7-dim)) if dim<8 else sum(comb(ni,j)for j in range(0,ni+1,2)if abs(ni-2*j)==v)//2 for v in range(ni%4,ni,4)]
 return b
def dual(y,b,cols):
 if y is None:assert not cols;return
 assert len(y)==len(b) and sum(a*z for a,z in zip(y,b))<0
 assert all(sum(a*z for a,z in zip(y,c))>=0 for c in cols)
def kblock(t,i,r,di):return key(t)+(i,tuple(r),tuple(di))
# Trivial final block exclusions use old simpler exact construction.
f=json.load(open('astra-rank8-D71-block-spectra.json'));assert not f['live'];st=set()
for t,n,mask,y in f['excluded']:
 D,R,m,k,ys=t;a,b,c=spec[D,R,m,k]; V=(1,-3,5,-7)
 b=[255]+[v-ys.count(q)for v,q in zip((a,b,c,k),V)]+[256*j-j*j for j in n]+[45 for j in n if j==10]
 cols=[]
 for Y in itertools.product(V,repeat=4):
  X=[inv(Y,j)//2 for j in range(4)]
  if any(abs(w)>j or (w-j)%4 or ((mask>>i)&1 and abs(w)==j) or (j==10 and abs(w)not in (2,6))for i,(j,w)in enumerate(zip(n,X))):continue
  cols.append([1]+[Y.count(v)for v in V]+[w*w for w in X]+[int(abs(w)==6)for w,j in zip(X,n)if j==10])
 dual(y,b,cols);st.add(key(t)+(mask,))
assert st=={key(t)+(mask,)for t,n,ms in triv for mask in ms}
print('PASS trivial D71',len(st))
# Exact dimension possibilities from even centroid and isotropic radical of evaluation Gram.
expset=set()
for t,i,rs in non:
 for ranks in rs:
  ds=[range(max(r,(ni-1).bit_length()),min(8,(ni+r)//2-1,ni-2)+1)if ni else [0] for ni,r in zip(t[-1],ranks)]
  for dims in itertools.product(*ds):expset.add(kblock(t,i,ranks,dims))
d2=json.load(open('astra-rank8-D71-nontrivial-blocks.json'));seen=set()
for t,i,ranks,dims,y in d2['excluded']:
 key2=kblock(t,i,ranks,dims);assert key2 in expset and key2 not in seen;seen.add(key2)
 dual(y,target(t,ranks,dims),[c for Y,X,c in patterns(tuple(t[-1]),tuple(ranks),tuple(dims))])
for t,i,ranks,dims,y in d2['live']:
 key2=kblock(t,i,ranks,dims);assert key2 in expset and key2 not in seen;seen.add(key2)
assert seen==expset
print('PASS dimension and block tests',len(seen),'excluded',len(d2['excluded']))
# P0 bent quad in affine6-flat. Transform magnitude28 on its annihilator, 4 elsewhere.
def Pcolumns(t,i,ranks,dims):
 n=t[-1];Tmass=(sum(comb(v,2)for v in n)-255-28)//2
 small=[j for j,(r,ni,di)in enumerate(zip(ranks,n,dims))if r==2 and ni==10 and di==5]
 for Y,X,c in patterns(tuple(n),tuple(ranks),tuple(dims)):
  EU=sum(E for E in (2*y*y-24 for y in Y))//4
  for p in (-28,-4,4,28):
   if (EU-p)%2:continue
   T=(EU-p)//2
   if abs(T)>Tmass or T%2!=Tmass%2:continue
   if small and Tmass==7 and T!=(7 if abs(X[small[0]])in(6,10)else -1):continue
   yield Y,X,p,T,c+[int(abs(p)==28),p,T,T*T,p*T]
def Ptarget(t,ranks,dims):
 Tmass=(sum(comb(v,2)for v in t[-1])-255-28)//2
 return target(t,ranks,dims)+[3,-28,-Tmass,256*Tmass-Tmass*Tmass,-28*Tmass]
d3=json.load(open('astra-rank8-D71-final-fourier.json'));seen=set();expect={kblock(t,i,r,di)for t,i,r,di,_ in d2['live']}
for t,i,r,di in d3['structural']:
 assert any(ri==2 and ni==8 or ri==2 and ni==10 and dim==4 for ri,ni,dim in zip(r,t[-1],di))
 k=kblock(t,i,r,di);assert k in expect and k not in seen;seen.add(k)
for t,i,r,di,y in d3['excluded']:
 k=kblock(t,i,r,di);assert k in expect and k not in seen;seen.add(k)
 dual(y,Ptarget(t,r,di),[c for *_,c in Pcolumns(t,i,r,di)])
for t,i,r,di,y in d3['live']:
 k=kblock(t,i,r,di);assert k in expect and k not in seen;seen.add(k)
assert seen==expect
print('PASS P0 Fourier',len(seen),'structural',len(d3['structural']),'dual',len(d3['excluded']))
# Independently reconstruct small rank2 cells (ANF, direct truth transform).
for dim,size in [(3,8),(4,8),(4,10),(5,10)]:
 N=1<<dim;deg=dim-2;mon=[m for m in range(N)if m.bit_count()<deg];top=(1<<deg)-1
 low=[sum(1<<x for x in range(N)if x&m==m)for m in mon];f=sum(1<<x for x in range(N)if x&top==top);good=0
 for k in range(1<<len(low)):
  if k:f^=low[(k&-k).bit_length()-1]
  if f.bit_count()!=size:continue
  A=[x for x in range(N)if f>>x&1]
  mul=collections.Counter(a^b for a,b in itertools.combinations(A,2))
  if max(mul.values())>3:continue
  assert dim==5 and size==10
  assert collections.Counter(mul.values())=={1:24,3:7}
  T={0}|{g for g,v in mul.items()if v==3}
  assert all(x^y in T for x in T for y in T)
  assert len(mul)==31
  good+=1
 assert good==(2048 if dim==5 else 0)
print('PASS small rank-two cells')
# Independent bitset enumeration of phase profiles: no Walsh formula or solver.
@cache
def phase_part(d,polar):
 N=1<<d;allbits=(1<<N)-1
 l=[sum(1<<x for x in range(N)if (x&a).bit_count()%2)for a in range(N)]
 q=sum(1<<x for x in range(N)if sum((x>>(2*k)&3)==3 for k in range(d//2))%2)
 pool=[tuple(v^(q if polar>>j&1 else 0)for v in l)for j in range(3)]
 ans=set()
 for a,b,c in itertools.product(*pool):
  h=[]
  for j in range(8):
   x=(a if j&1 else a^allbits)&(b if j&2 else b^allbits)&(c if j&4 else c^allbits)
   h.append(x.bit_count())
  ans.add(tuple(h))
 return ans
@cache
def phase_profiles(p2,p6):
 ans=set()
 for a,b in itertools.product(phase_part(2,p2),phase_part(6,p6)):
  x=tuple(sum(a[j]*b[i^j]for j in range(8))for i in range(8))
  ans.add((tuple(z-int(j==0)for j,z in enumerate(a)),tuple(z-a[j]for j,z in enumerate(x))))
 return sorted(ans)
def poles(n,r):
 a=[(int(q in(2,8)),int(q in(6,8)))for q in r]
 a=[(x^(v%4==2),y^(v%4==2))for (x,y),v in zip(a,n)]
 assert all(sum(x[k]for x in a)%2==0 for k in range(2))
 return tuple(sum(v[j]<<i for i,v in enumerate(a[:3]))for j in range(2))
def phasecols(t,i,r,di,refine=False,cross=False):
 n=t[-1]
 for Y,X,p,T,c in Pcolumns(t,i,r,di):
  # Survivors of previous P test contain no rank2 size10; Pcolumns exact.
  Z=[((j-w)//4)&1 for j,w in zip(n,X)];assert sum(Z)%2==0
  if refine and (abs(X[2])==8)!=(abs(p)==28):continue
  F2=inv([2*y*y-24 for y in Y],i)//4
  if cross and (F2 not in(0,16,-16)or abs(p)==28 and F2):continue
  group=sum(Z[j]<<j for j in range(3))+8*int(abs(p)==4)
  # P columns start [1] and last 5 include indicator of large P; replace these using group.
  col=[int(j==group)for j in range(16)]+c[1:-5]+c[-4:]
  if cross:col+=[int(abs(F2)==16)]
  yield group,col
def phaseb(t,r,di,j,cross=False):
 big,small=phase_profiles(*poles(t[-1],r))[j]
 b=big+small+tuple(Ptarget(t,r,di)[1:-5])+tuple(Ptarget(t,r,di)[-4:])
 return list(b)+([28]if cross else [])
def kphase(t,i,r,di,j):return kblock(t,i,r,di)+(j,)
d4=json.load(open('astra-rank8-D71-phase-lp.json'));seen=set()
expected4={}
for t,i,r,di,y in d3['live']:
 p=phase_profiles(*poles(t[-1],r));assert len(p)==272
 expected4.update({kphase(t,i,r,di,j):(t,i,r,di,j)for j in range(len(p))})
@cache
def phasecache(tup,ns,i,r,di):
 t=list(tup[:4])+[list(tup[4:]),list(ns)]
 return list(phasecols(t,i,r,di))
for t,i,r,di,j,y in d4['excluded']:
 k=kphase(t,i,r,di,j);assert k in expected4 and k not in seen;seen.add(k)
 b=phaseb(t,r,di,j);cols=phasecache(key(t),tuple(t[-1]),i,tuple(r),tuple(di))
 dual(y,b,[c for g,c in cols if b[g]])
for t,i,r,di,j,y in d4['live']:
 k=kphase(t,i,r,di,j);assert k in expected4 and k not in seen;seen.add(k)
assert seen==set(expected4) and d4['pre']==0
print('PASS phase profiles',len(seen),'excluded',len(d4['excluded']))
# Last two use no dual: both require nonempty group with no compatible type.
for t,i,r,di,j,y in d4['live']:
 assert t[-1]==[18,12,8,12] and i==2 and r==[2,8,6,8]and di==[8,8,6,8]
 Tmass=(sum(comb(v,2)for v in t[-1])-255-28)//2;assert Tmass==15
 # pair count for quotient 2 is 18*8+12*12=288, so its entire excess consists of 32 single excesses.
 assert 18*8+12*12-256==32
 b=phaseb(t,r,di,j,True);groups={g for g,c in phasecols(t,i,r,di,True,True)}
 absent=[g for g in range(16)if b[g]>0 and g not in groups];assert absent
 print('PASS final phase',t[:5],j,'missing required groups',absent)
print('D71 eliminated')
