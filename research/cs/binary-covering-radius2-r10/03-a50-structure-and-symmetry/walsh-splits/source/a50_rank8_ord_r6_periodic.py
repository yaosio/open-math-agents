from itertools import combinations,product
from collections import Counter
B=[0,1,2,4,8,16];L=[x for x in range(32)if x not in B]
H=Counter()
for a,b in combinations(L,2):
 T=B+[a,b];M=[sum(1<<(p^x)for x in T)for p in range(32)]
 E=0;nears=[];U=set()
 for C in combinations(range(1,32),3):
  n=(M[0]|M[C[0]]|M[C[1]]|M[C[2]]).bit_count()
  if n>=30:nears.append(C);U.update(C)
  E+=n==32
 if E:
  S={0}
  for p in U:S|={x^p for x in S}
  assert len(S)<=16
  H[E,len(nears),len(S)]+=1
assert H=={(2,6,8):90,(6,6,16):10}
print('all exact/near tiler directions union in a common hyperplane',H)
for n in [(4,4,4,4),(3,5,4,4),(3,4,5,4),(3,4,4,5)]:
 for z in range(4):
  keep=[]
  for a in product((0,4),repeat=4):
   for b in product(*[range(v+1)if i==0 or v!=4 else (0,4)for i,v in enumerate(n)]):
    if any(sum(a[i]*b[i^d]+(4-a[i])*(n[i^d]-b[i^d])for i in range(4))!=32 for d in range(4)):continue
    ok=True
    for d in range(1,4):
     m0=b[d]+(8 if d==z else 0);m1=n[d]-b[d]+(8 if d==z else 0)
     for i in range(4):
      if i>=i^d:continue
      j=i^d
      m0+=a[i]*a[j]+(4-a[i])*(4-a[j])+b[i]*b[j]+(n[i]-b[i])*(n[j]-b[j])
      m1+=a[i]*(4-a[j])+(4-a[i])*a[j]+b[i]*(n[j]-b[j])+(n[i]-b[i])*b[j]
     if min(m0,m1)<32:ok=False;break
    if ok:keep.append((a,b))
  assert not keep
  print(n,z,'surviving',len(keep))
