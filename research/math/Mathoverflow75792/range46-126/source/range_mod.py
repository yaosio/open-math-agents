from range_shared import *
from residues import maxres
import numpy as np
class MS(Shared):
 def __init__(self,K,mods):super().__init__(K);self.A={m:maxres(K,m) for m in mods};self.modrej=Counter()
 def reach(self,n,k):
  if 0<k<len(self.E) and not cheap(self.E,n,k) and n>k:
   for m,A in self.A.items():
    if A[k,n%m]<n:self.modrej[m]+=1;return False
  return super().reach(n,k)
if __name__=='__main__':
 K=117;mods=list(map(int,sys.argv[1:]));t=time.perf_counter();s=MS(K,mods);print('table time',time.perf_counter()-t,flush=True)
 for m,A in s.A.items():np.save(f'intcomplexity/res-{m}-{K}.npy',A)
 t=time.perf_counter()
 for n in range(46,60):
  assert not s.reach(2**n,2*n-1);print(n,len(s.dag),len(s.max_false),flush=True)
 print('seconds',time.perf_counter()-t,'modrej',dict(s.modrej),'primes',len({p for f in s.factorizations.values() for p in f}),flush=True)
 json.dump({'E':s.E,'dag':[[a,b,v] for (a,b),v in s.dag.items()],'factorizations':list(s.factorizations.items()),'max_false':s.max_false,'mods':mods},open('intcomplexity/shared-mod-'+'-'.join(map(str,mods))+'.json','w'))
