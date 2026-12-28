from sidon_quadratic_probe import sidon,norm,stats,greedy
import random,itertools,collections,time
def gf_tables(m):
 N=1<<m
 # Search polynomials whose x has all nonzero elements in its cycle.
 for poly in range(N|1,2*N,2):
  seen=set();xs=[];a=1
  while a and a not in seen:
   seen.add(a);xs.append(a);a<<=1
   if a&N:a^=poly
  if len(xs)==N-1 and a==1:
   log=[None]*N
   for i,a in enumerate(xs):log[a]=i
   return xs,log,poly
 raise ValueError
def qform(S,m):
 # O(m^2 |S|), quadratic form coefficients plus radical rank
 S=norm(S)
 lin=[sum((x>>i)&1 for x in S)//2%2 for i in range(m)]
 B=[sum((sum(((x>>i)&1)*((x>>j)&1) for x in S)%2)<<j for j in range(m)) for i in range(m)]
 assert all(not ((B[i]>>i)&1) for i in range(m))
 # evaluate Gauss sum using elimination (symplectic basis)
 def Q(x):
  v=sum(lin[i] for i in range(m) if (x>>i)&1)
  for i in range(m):
   if (x>>i)&1:v+=(B[i]&x&((1<<i)-1)).bit_count()
  return v%2
 def polar(x,y):
  return sum((B[i]&y).bit_count() for i in range(m) if (x>>i)&1)%2
 basis=[1<<i for i in range(m)];sgn=1;rho=0
 while True:
  pair=next(((i,j) for i,j in itertools.combinations(range(len(basis)),2) if polar(basis[i],basis[j])),None)
  if pair is None:break
  i,j=pair;a,b=basis[i],basis[j]
  if Q(a) and Q(b):sgn=-sgn
  rho+=2
  basis=[x^(a if polar(x,b) else 0)^(b if polar(x,a) else 0) for k,x in enumerate(basis) if k not in pair]
 if any(Q(x) for x in basis):sgn=0
 return rho,sgn
def extend(S,N,rng,target):
 valid=set(range(N))-set(S)
 for a,b,c in itertools.combinations(S,3):valid.discard(a^b^c)
 while len(S)<target and valid:
  x=rng.choice(tuple(valid));valid.remove(x)
  for a,b in itertools.combinations(S,2):valid.discard(a^b^x)
  S.append(x)
 return S
if __name__=='__main__':
 for n in [5,6]:
  t=time.monotonic();N=1<<(2*n);q=1<<n;E,L,p=gf_tables(2*n)
  U=[E[i*(q-1)] for i in range(q+1)];assert sidon(U)
  print('n',n,'poly',hex(p),'circle',qform(U,2*n),flush=True)
  rng=random.Random(n);C=collections.Counter();examples={}
  for drop in [1,2,3,4,5,6]:
   H=collections.Counter()
   for t1 in range(35 if n==5 else 12):
    S=extend(rng.sample(U,len(U)-drop),N,rng,q+1)
    if len(S)<q+1:continue
    assert sidon(S)
    a=qform(S,2*n);H[a]+=1;examples.setdefault(a,S)
    if a!=(2*n,-1):
     print('COUNTEREXAMPLE',n,a,S,flush=True)
     raise SystemExit
   print('drop',drop,H,flush=True);C.update(H)
  print('overall',n,C,'sec',time.monotonic()-t,flush=True)
