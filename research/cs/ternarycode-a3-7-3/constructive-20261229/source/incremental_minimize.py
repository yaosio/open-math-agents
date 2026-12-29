"""Deletion minimization of positive assumption cores using persistent SAT."""
import time
def minimize(core,cmd,lim=5):
 core=sorted(set(core));queries=0;t=time.monotonic()
 def solve(q):
  nonlocal queries
  queries+=1;rc,*failed=cmd('S '+str(lim)+' '+str(len(q))+' '+' '.join(map(str,q)))
  if rc==20:
   assert failed and set(failed)<=set(q)
   return sorted(set(failed))
  return None
 # Drop arbitrary negative assumptions by replaying positive-only core.
 q=solve(core)
 if q is None:return core,queries,time.monotonic()-t
 core=q
 step=max(1,len(core)//2)
 while step>=1:
  i=0
  while i<len(core):
   if len(core)<=2:break
   q=core[:i]+core[i+step:]
   if not q:i+=step;continue
   z=solve(q)
   if z is not None:
    core=z;i=0
    step=min(step,max(1,len(core)//2))
   else:i+=step
  if step==1:break
  step=max(1,step//2)
 return core,queries,time.monotonic()-t
