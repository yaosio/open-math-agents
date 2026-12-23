"""Second complete search, using monotone failed-used-set dominance.
If a state (Z,U) fails, any (Z,V) with U subset V fails, since it permits
fewer future disjoint prime rows and acceptance depends only on final Z.
"""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from math import gcd
from collections import defaultdict
import signal,json,time
s=SourceFileLoader('tight',str(Path(__file__).with_name('tight-rank-two-search.py'))).load_module()
def search(n):
 cap=68*n*n;failed=defaultdict(list);count=0;dom=0
 def visit(Z,used):
  nonlocal count,dom
  assert Z<=cap
  if gcd(Z,n)==1:return []
  if any(v<=used for v in failed.get(Z,[])):dom+=1;return None
  count+=1
  if not any(n%p==0 and Z%p==0 for p in used):
   for fn in [s.cyc_candidates,s.single]:
    for data,H,S,W in fn(Z,used,n):
     tail=visit(W,used|frozenset(p for p,_ in data))
     if tail is not None:return [(data,H,S,W)]+tail
  failed[Z]=[v for v in failed[Z] if not used<=v]+[used]
  return None
 path=visit(n,frozenset())
 return {'n':n,'path':path,'states':count,'dominated':dom,'residuals':len(failed),'minimal_failed_sets':sum(map(len,failed.values()))}
if __name__=='__main__':
 t=time.monotonic();r=search(17**8*101);r['elapsed']=round(time.monotonic()-t,3);print(r,flush=True)
