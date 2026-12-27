from itertools import product
from pathlib import Path
v=iter(map(int,Path('a50-t10-rank7-joint-options.in').read_text().split()))
nr=next(v)
def walsh(seq):
 return [sum(s if (i&j).bit_count()%2==0 else -s for j,s in enumerate(seq)) for i in range(4)]
roots=[]
for g in (0,1):
 for w1,w2,w3 in product(range(-16,17,2),repeat=3):
  W=(50,w1,w2,w3)
  if any((W[i]-(0 if (g&i).bit_count()%2 else 2))%4 for i in range(1,4)):continue
  F=walsh(W);R=walsh((103,*[(w*w-246)//2 for w in W[1:]]))
  if F[0]>=80 and all(x>=0 and x%4==0 for x in F+R):roots.append((g,tuple(x//4 for x in R)+tuple(F[i]//4-20*(i==0)for i in range(4))))
assert nr==len(roots)==5
for root,(g,M) in enumerate(roots):
 assert next(v)==g
 assert tuple(next(v)for _ in range(8))==M
 for k in range(11):
  X=10-2*k
  for ga in (0,1):
   S=set()
   # enumerate exact layer singleton Fourier values, transform to four W,
   # then infer residual Fourier values; independent of primary W enumeration.
   for y in product(*(range(-m,m+1,2)for m in M[4:])):
    F=list(y);F[0]+=2*X
    W=walsh(F)
    if any(abs(w)>16 or (w-(0 if ga^((g&i).bit_count()%2) else 2))%4 for i,w in enumerate(W)):continue
    Q=walsh([(w*w-2*X*X-46)//2 for w in W])
    if any(q%4 or abs(q)>4*m or (q-4*m)%8 for q,m in zip(Q,M[:4])):continue
    S.add(tuple(q//4 for q in Q)+y)
   n=next(v);out={tuple(next(v)for _ in range(8))for _ in range(n)}
   assert len(out)==n and out==S,(root,k,ga,len(out),len(S))
 print('PASS root',root)
assert next(v,None) is None
