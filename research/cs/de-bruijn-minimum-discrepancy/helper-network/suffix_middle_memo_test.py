"""Identical suffix middle search with bounded collision-safe failed-state cache.
Only exact equality of remaining labels, endpoints and relative phase prunes."""
from agent_suffix_gadget import suffix
from agent_binary_quotient import build
import subprocess,sys
for k in map(int,sys.argv[1:] or [6,7,8,9]):
 S,Z=suffix(k);R,A,root,p=build(k);target=R.index(((1<<(k-1))-1)^2,2,0) if False else R.index((((1<<(k-1))-1)^2,2,0));edge=next(i for i,(s,t,l,w)in enumerate(A)if s==root and l==0)
 inp=f'{k} {len(R)} {len(A)} {edge} {p} {target} 1 {len(Z)}\n'+''.join(f'{s} {t} {l} {w}\n'for s,t,l,w in A)+' '.join(map(str,Z))+'\n'
 for mode in (0,1):
  r=subprocess.check_output(['/tmp/suffix_middle_memo','15000000','0',str(mode)],input=inp,text=True);print(k,mode,r.splitlines()[0],flush=True)
