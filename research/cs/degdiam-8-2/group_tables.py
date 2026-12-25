"""Construct split extensions C5 ⋊ H (|H|=12), C7 ⋊ H (|H|=9), and A5."""
import itertools,json
from pathlib import Path
def table(L,mul):
 idx={x:i for i,x in enumerate(L)};return [[idx[mul(a,b)]for b in L]for a in L]
def cyclic(n):return [[(i+j)%n for j in range(n)]for i in range(n)]
def product(a,b):return table(list(itertools.product(range(a),range(b))),lambda x,y:((x[0]+y[0])%a,(x[1]+y[1])%b))
def even(p):return sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p)))%2==0
def alt(n):return table([p for p in itertools.permutations(range(n))if even(p)],lambda p,q:tuple(p[q[i]]for i in range(n)))
L=list(itertools.product(range(6),range(2)))
D=table(L,lambda x,y:((x[0]+(-1)**x[1]*y[0])%6,x[1]^y[1]))
Dic=table(L,lambda x,y:((x[0]+(-1)**x[1]*y[0]+3*(x[1]&y[1]))%6,x[1]^y[1]))
def hom(T,m):
 n=len(T);gens=[];reached={0}
 while len(reached)<n:
  g=min(set(range(n))-reached);gens.append(g);Q=list(reached)
  for x in Q:
   for y in gens:
    z=T[x][y]
    if z not in reached:reached.add(z);Q.append(z)
 for G in itertools.product(range(m),repeat=len(gens)):
  phi=[None]*n;phi[0]=0;Q=[0];ok=True
  for x in Q:
   for y,a in zip(gens,G):
    z=T[x][y];b=(phi[x]+a)%m
    if phi[z] is None:phi[z]=b;Q.append(z)
    elif phi[z]!=b:ok=False;break
   if not ok:break
  if ok and all(phi[T[i][j]]==(phi[i]+phi[j])%m for i in range(n)for j in range(n)):yield phi
def semi(p,T,phi,g):
 n=len(T);L=list(itertools.product(range(n),range(p)))
 return table(L,lambda x,y:(T[x[0]][y[0]],(x[1]+pow(g,phi[x[0]],p)*y[1])%p))
out=[]
for name,T in [('C12',cyclic(12)),('C6xC2',product(6,2)),('D12',D),('Dic12',Dic),('A4',alt(4))]:
 for phi in hom(T,4):
  if not any(phi):continue # abelian-factor cases with nonabelian H may still be useful; include all below
  out.append(('C5_'+name+'_'+''.join(map(str,phi)),semi(5,T,phi,2)))
 out.append(('C5_direct_'+name,semi(5,T,[0]*12,2)))
for name,T in [('C9',cyclic(9)),('C3xC3',product(3,3))]:
 for phi in hom(T,6):
  if any(phi):out.append(('C7_'+name+'_'+''.join(map(str,phi)),semi(7,T,phi,3)))
out.append(('A5',alt(5)))
with open('group-tables.txt','w')as f:
 for name,T in out:
  n=len(T);assert T[0]==list(range(n))and all(sorted(r)==list(range(n))for r in T)
  assert all(T[T[a][b]][c]==T[a][T[b][c]]for a in range(n)for b in range(n)for c in range(n))
  print(name,n,file=f);print(*(x for r in T for x in r),file=f)
print('tables',len(out))
