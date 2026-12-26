from mean_helper_graph import *
def go(N):
 seen=set();types=Counter()
 for w in itertools.product(range(3),repeat=N):
  r=(-sum(w))%N;s=w[r:]+tuple(x+1 for x in w[:r]);m=sum(s)//N
  V=tuple(a+1-m for a in s);v=tuple(a%5 for a in V)
  if V in seen:continue
  seen.add(V);nz=sum(x!=0 for x in deltas(v))
  if nz<=10:continue
  I=-1 if min(V)<0 else 0
  A=V[0];S=tuple(sorted(set(V[1:])))
  for b in set(range(5))-set(v[1:]):
   if free((b,)+v[1:]):types[I,A,S,b]+=1
 print(N,len(types),'dense types',sum(types.values()),flush=True)
 for t,n in sorted(types.items()):print(t,n,flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):go(n)
