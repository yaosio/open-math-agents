"""Second algebraic restriction on uncovered points of ternary length seven.
Over GF(3), let J_i sum along coordinate i, so J_i^2=0 and J_i commute.
B=I+A = (1-7)I+sum J_i = sum J_i, hence B^3=0.
With disjoint radius-one balls, h=1-Bx; B^2 h=0 since B1=15*1=0.
B^2 = 2 sum_{i<j} J_iJ_j; center multiplicity21 and neighbor
multiplicity6 both vanish mod3. Therefore every vertex has a number
of uncovered distance-two points divisible by three. This is an exact
necessary condition (not an upper bound or a solved construction).
"""
from itertools import product,combinations
import pathlib,time
F=list(product(range(3),repeat=7));ix={w:i for i,w in enumerate(F)}
def shell(w,k):
 for I in combinations(range(7),k):
  for vv in product(*[[x for x in range(3) if x!=w[i]] for i in I]):
   u=list(w)
   for i,v in zip(I,vv):u[i]=v
   yield ix[tuple(u)]
D2=[list(shell(w,2)) for w in F]
# GF(3) rows in two bitplanes; exact addition.
def add(a,b):
 x,y=a;u,v=b;return (x&~(u|v))|(u&~(x|y))|(y&v), (y&~(u|v))|(v&~(x|y))|(x&u)
def rank():
 basis={};chosen=[]
 for i,S in enumerate(D2):
  a,b=sum(1<<j for j in S),0
  while a|b:
   j=(a|b).bit_length()-1
   if j not in basis:
    if b>>j&1:a,b=b,a
    basis[j]=(a,b);chosen.append(i);break
   u,v=basis[j]
   if a>>j&1:u,v=v,u
   a,b=add((a,b),(u,v))
 return chosen
if __name__=='__main__':
 t=time.monotonic();R=rank();print('GF(3) shell2 check rank',len(R),'dimension',2187-len(R),'secs',time.monotonic()-t)
 for seed in (1,2,3):
  A={ix[tuple(map(int,w))] for w in pathlib.Path(f'/tmp/a373-fiber-seed-orbseed-{seed}.txt').read_text().split()};assert len(A)==99
  H=set(range(2187))-{i for a in A for i in [a,*shell(F[a],1)]};assert len(H)==702
  vals=[sum(j in H for j in S) for S in D2]
  assert all(v%3==0 for v in vals)
  print('seed',seed,'range',min(vals),max(vals),'all shell2 counts divisible by3')
