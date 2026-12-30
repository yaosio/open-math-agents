"""Fourth-order global mixed-box occupancy moment inequalities.
For each family (r fixed, b binary, other axes ternary), all actual box
counts lie in a finite integer interval. Their first four binomial moments
are exact linear functions of the four-point isometry-orbit variables.
All integer-nonnegative quartic polynomials then give global linear cuts.
"""
import numpy as np,sys,itertools
from pathlib import Path
from math import comb,gcd
from fractions import Fraction
from scipy.sparse import csr_matrix,save_npz
M=int(sys.argv[1]);mode=sys.argv[2];cache=Path('scratch-cache');prefix=cache/f'four-point-{M}-{mode}';N=2187
v=np.load(str(prefix)+'-strong-candidate.npy');nv=len(v)
keys=[(r,b) for r in range(8) for b in range(8-r)];ki={z:i for i,z in enumerate(keys)}
T=np.zeros((len(keys),5,nv),np.int64)
for line in open('/tmp/a373-four-point-ambient-axes.txt'):
 i,k,amb,*rest=map(int,line.split());W=np.array(rest[comb(k,2):]).reshape(k,7)
 P=np.zeros((8,8),np.int64);P[0,0]=1
 for j in range(7):
  t=len(set(W[:,j]));fix=3 if t==0 else 1 if t==1 else 0;binary=3 if t==0 else 2 if t==1 else 1 if t==2 else 0
  Q=P.copy();Q[1:,:]+=fix*P[:-1,:];Q[:,1:]+=binary*P[:,:-1];P=Q
 for z,j in ki.items():T[j,k,i]=amb*P[z]
# Exact known99 validation on three direct box families.
q=[]
for line in open('/tmp/a373-four-point-known99-moments.txt'):
 i,k,n,a=map(int,line.split());q.append(Fraction(2187*n,99*a))
w=list(map(int,open('/tmp/a373-switched-99-codes.txt').readlines()[1].split()));F=[]
for x in w:
 t=[]
 for j in range(7):t.append(x%3);x//=3
 F.append(t[::-1])
F=np.array(F)
for r,b in [(3,0),(0,2),(1,1),(0,3)]:
 ex=[0]*5
 for I in itertools.combinations(range(7),r):
  for J in itertools.combinations([j for j in range(7) if j not in I],b):
   for x in itertools.product(range(3),repeat=r):
    for y in itertools.product(range(3),repeat=b):
     z=np.ones(len(F),bool)
     for j,a in zip(I,x):z&=F[:,j]==a
     for j,a in zip(J,y):z&=F[:,j]!=a
     c=int(z.sum())
     for j in range(5):ex[j]+=comb(c,j) if c>=j else 0
 for j in range(5):assert sum(int(a)*z for a,z in zip(T[ki[r,b],j],q))==Fraction(2187*ex[j],99)
 print('known99 exact mixed box moment PASS',r,b,ex,flush=True)
mixed=[[1,1,1,3,9,18,38,111],[1,1,2,6,12,33,74],[1,2,4,9,22,54],[2,3,6,18,42],[2,6,12,28],[4,8,22],[8,16],[16]]
bound={z:(0,mixed[z[1]][7-z[0]-z[1]]) for z in keys}
bound[0,0]=(M,M)
if M==100:bound[3,0]=(0,8) # independently reproduced Astra theorem (published catalogs)
if M==111:
 bound[1,0]=(37,37);bound[0,1]=(74,74);bound[2,0]=(4,17);bound[0,2]=(41,54);bound[1,1]=(20,33)
elif M==105 and mode!='pub':
 bound[1,0]=(35,35);bound[0,1]=(70,70);bound[2,0]=(2,17);bound[0,2]=(37,52);bound[1,1]=(18,33)
elif M==100 and mode!='pub':
 bound[1,0]=(30,38);bound[0,1]=(62,70);bound[0,2]=(0,52)
# Every free-coordinate split has 3 fixed slices Q and 3 two-color
# subboxes R; P=Q+R (complementary), R=sum two distinct Q. Propagate
# exact integer intervals globally through these identities.
initial=dict(bound)
for step in range(100):
 old=dict(bound)
 for r,b in keys:
  if r+b==7:continue
  P=(r,b);Q=(r+1,b);R=(r,b+1)
  lp,up=bound[P];lq,uq=bound[Q];lr,ur=bound[R]
  bound[P]=(max(lp,lq+lr,3*lq,(3*lr+1)//2),min(up,uq+ur,3*uq,(3*ur)//2))
  bound[Q]=(max(lq,lp-ur,lr-uq),min(uq,up-lr,ur-lq))
  bound[R]=(max(lr,lp-uq,2*lq),min(ur,up-lq,2*uq))
 assert all(l<=u for l,u in bound.values()),bound
 if bound==old:break
print('mixed interval fixed point',[(z,initial[z],bound[z]) for z in keys if bound[z]!=initial[z]],flush=True)
rows=[];seen=set()
def diffs(f):
 values=[int(f(n)) for n in range(5)];a=[]
 for i in range(5):
  a.append(values[0]);values=[values[j+1]-values[j] for j in range(len(values)-1)]
 return a
for (r,b),ind in ki.items():
 l,u=bound[r,b];P=T[ind]@v;old=len(rows);checks=0;bad=0;max_vi=0.
 def test(f,tag):
  global checks,bad,max_vi
  co=diffs(f);checks+=1
  # Verify exact integer nonnegativity on all allowed box occupancies.
  assert all(f(n)>=0 for n in range(l,u+1)),(r,b,tag,l,u)
  vi=-float(np.array(co,dtype=float)@P)
  if vi<=1e-6:return
  row=-sum(int(c)*T[ind,j].astype(object) for j,c in enumerate(co) if c)
  if not np.any(row):return
  g=0
  for x in row:g=gcd(g,int(x))
  row=np.array([int(x)//max(1,g) for x in row],np.int64)
  if row.tobytes() not in seen:seen.add(row.tobytes());rows.append(row)
  bad+=1;max_vi=max(max_vi,vi)
 test(lambda n:n-l,'linear low');test(lambda n:u-n,'linear high')
 if u-l<=3:
  for j in range(5-(u-l+1)):
   def f(n,j=j):
    z=n**j
    for a in range(l,u+1):z*=n-a
    return z
   test(f,'support equality positive');test(lambda n:-f(n),'support equality negative')
 else:
  test(lambda n:(n-l)*(u-n),'quadratic bounds')
  for a in range(l,u):
   test(lambda n,a=a:(n-a)*(n-a-1),'integer quadratic')
   test(lambda n,a=a:(n-l)*(n-a)*(n-a-1),'lower cubic')
   test(lambda n,a=a:(u-n)*(n-a)*(n-a-1),'upper cubic')
   test(lambda n,a=a:(n-l)*(u-n)*(n-a)*(n-a-1),'endpoint quartic')
   for b2 in range(a+2,u):
    test(lambda n,a=a,b2=b2:(n-a)*(n-a-1)*(n-b2)*(n-b2-1),'quartic')
 if bad:print('box',r,b,'range',l,u,'tests',checks,'violations',bad,'new unique',len(rows)-old,'max unscaled',max_vi,flush=True)
R=csr_matrix(np.array(rows,np.int64).reshape(-1,nv));save_npz(str(prefix)+'-box-moment-cuts.npz',R)
print('RESULT',R.shape,'max coefficient',max([0]+[abs(int(x)) for x in R.data]),flush=True)
