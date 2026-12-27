from itertools import permutations,combinations
import a50_mod3_seed_structured_flats as M
import json,collections
A=json.load(open('a50-order3-seven-holes.json'));B=M.span(M.bb);R=[0]+[(sum(x^d in A for x in A)//2-1)%3 for d in range(1,1024)]
sp=[2,3,5,9,13]
C=[(a,b,8-a-b)for a in range(9)for b in range(9-a)]
@__import__('functools').lru_cache(None)
def perms(c):return sorted(set(permutations([i for i,n in enumerate(c)for _ in range(n)])))
mat=set()
for p in C:
 for q in C:
  if sum(p[i]*q[j]*((i+j)%3)for i in range(3)for j in range(3))!=16:continue
  for u in perms(p):
   if u[0]!=0:continue
   for v in perms(q):mat.add(tuple((x+y)%3 for x in u for y in v))
print('low-mass additive matrices',len(mat),flush=True)
def W(a):
 a=list(a)
 for k in (1,2,4,8,16,32):
  for i in range(0,64,2*k):
   for j in range(i,i+k):
    x,y=a[j],a[j+k];a[j]=x+y;a[j+k]=x-y
 return tuple(x%3 for x in a)
for a,b in combinations(sp,2):
 ba=M.basis([0]+[y for y in M.slopes if M.slopes[y]==a]);bb=M.basis([0]+[y for y in M.slopes if M.slopes[y]==b]);assert len(M.span(ba+bb))==64
 idx=[8*sum(M.parity(y&x)<<j for j,y in enumerate(ba))+sum(M.parity(y&x)<<j for j,y in enumerate(bb))for x in range(64)]
 rows=[W([m[i]for i in idx])for m in sorted(mat)]
 # Fourier of unchanged remainder in structured group coordinates.
 out=[]
 for v in range(16):
  if v in (a,b):out.append((0,)*64)
  else:out.append(W([R[B[x+64*v]]for x in range(64)]))
 # actual sign constraints independently checked on all quotient chars z for each y.
 allowed=[]
 for y in range(64):
  ok=[(x,t)for x in range(3)for t in range(3)if all(((sum(out[v][y]*(1-2*M.parity(z&v))for v in range(16))+x*(1-2*M.parity(z&a))+t*(1-2*M.parity(z&b)))%3 in (0,2) or (y==0 and z==0))for z in range(16))]
  allowed.append(set(ok))
 live=[]
 for i,u in enumerate(rows):
  for j,v in enumerate(rows):
   if all((x,y)in e for x,y,e in zip(u,v,allowed)):live.append((i,j))
 print(a,b,'rows',len(rows),'pairs',len(rows)**2,'valid',len(live),flush=True)
 if live:json.dump({'mat':sorted(mat),'idx':idx,'live':live},open(f'a50-mod3-seed-U-line-special-{a}-{b}.json','w'))
