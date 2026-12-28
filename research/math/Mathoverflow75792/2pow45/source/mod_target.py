from target import *
import collections
import numpy as np
class ModSearch(Search):
 def __init__(self,K,mods):
  super().__init__(K);self.A={m:np.load(f'intcomplexity/res-{m}-{K}.npy') for m in mods};self.modrejections=collections.Counter();self.modproof={}
 def reach(self,n,k):
  if 0<k<len(self.E) and self.E[k]>=n and n>k:
   for m,A in self.A.items():
    if int(A[k,n%m])<n:
     self.modrejections[m]+=1;self.modproof[n,k]=m;return False
  return super().reach(n,k)
if __name__=='__main__':
 n=45;K=89;T=2**45
 for mods in ([3],[9],[27],[81],[243],[3,8,9,16,27,32,64,81,125,243],[3,9,27,81,243,486,729,512,625]):
  s=ModSearch(K,mods);t=time.perf_counter();r=s.reach(T,K);print(mods,r,'dag',len(s.dag),'targets',len(s.max_false),'branches',s.add_branches+s.mul_branches,'primes',len({p for fs in s.factorizations.values() for p in fs}),'seconds',time.perf_counter()-t,'modreject',dict(s.modrejections),flush=True)
  json.dump({'mods':mods,'n':n,'E':s.E,'dag':[[a,b,v] for (a,b),v in s.dag.items()],'factorizations':list(s.factorizations.items()),'max_false':s.max_false,'modproof':[[a,b,m] for (a,b),m in s.modproof.items()]},open('intcomplexity/modtarget-'+'-'.join(map(str,mods))+'.json','w'))
