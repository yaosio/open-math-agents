import itertools
T=[8,1,2,1,2,1,0,1]
def wht(a):return [sum(a[j]*(-1)**((i&j).bit_count()%2)for j in range(8))for i in range(8)]
th=wht(T);R=set()
for g in range(8):
 D=[]
 for u in range(1,8):
  c=min(18-abs(th[u]),32//abs(th[u])if th[u]else 18)
  D.append([v for v in range(-c,c+1)if v%4==(0 if (u&g).bit_count()%2 else 2)])
 for x in itertools.product(*D):
  b=wht([34,*x])
  if any(v<0 or v%8 for v in b):continue
  b=[v//8 for v in b]
  e=[sum(T[i]*b[i^y]for i in range(8))-64 for y in range(8)]
  if min(e)<0:continue
  if any(sum(T[i]*T[i^d]+b[i]*b[i^d]for i in range(8))<128 for d in range(1,8)):continue
  k=min(tuple(b[i^s]for i in range(8))for s in range(8));R.add(k)
print(th,len(R));print(*sorted(R),sep='\n')
open('a50-rank9-special-21784-hist.in','w').write(''.join(' '.join(map(str,r))+'\n'for r in sorted(R)))
