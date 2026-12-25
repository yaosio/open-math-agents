"""Tighter rigorous coverage bounds for 42 fixed bootstrapping certificates."""
exec(open('controllable_six.py').read().split('# Pairwise inclusion-exclusion')[0])
import sys,time
K=int(sys.argv[1]) if len(sys.argv)>1 else 4
M=[tuple(sum(1<<i for i,g in enumerate(guards[e])if not R[e]or g&R[e])for e in range(2*n))for R in events]
S=[0]*(K+1);t=time.monotonic()
def rec(start,depth,mask):
 for j in range(start,len(M)):
  v=tuple(a&b for a,b in zip(mask,M[j]))
  if not all(v):continue
  S[depth]+=prod(z.bit_count()for z in v)
  if depth<K:rec(j+1,depth+1,v)
rec(0,1,((1<<F)-1,)*(2*n))
z=0
for i in range(1,K+1):
 z+=S[i]*(1 if i%2 else -1)
 print(i,'intersection sum',S[i], 'union',('upper'if i%2 else'lower'),z,'fraction',float(Fraction(z,base)),flush=True)
print('seconds',time.monotonic()-t)
