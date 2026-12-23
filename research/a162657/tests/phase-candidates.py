"""Target selected first bad target-only phases, not a grid of arbitrary n."""
from sympy import primerange,n_order
from importlib.machinery import SourceFileLoader
from pathlib import Path
import signal
s=SourceFileLoader('seq',str(Path(__file__).with_name('paid-walk-search.py')) if Path(__file__).with_name('paid-walk-search.py').exists() else 'lts-1945-dec23/paid-walk-search.py').load_module()
ps=list(primerange(13,150));out=[]
for i,p in enumerate(ps):
 for q in ps[i+1:]:
  d=p if q%p==1 else int(n_order(q,p)); e=int(n_order(p,q));c=f=1
  if q%p!=1:
   while pow(q,d,p**(c+1))==1:c+=1
  while pow(p,e,q**(f+1))==1:f+=1
  for a,b,phase in [((-c-1)%e or e,d-1,1),(e-1,(-f-1)%d or d,2)]:
   if a+b<3 or c%e==0 or f%d==0:continue
   n=p**a*q**b;out.append((n.bit_length(),n,p,q,a,b,phase,e,d,c,f))
def timeout(sig,frame):raise TimeoutError
signal.signal(signal.SIGALRM,timeout)
for bits,n,p,q,a,b,phase,*rest in sorted(out)[:18]:
 try:
  signal.alarm(8);r=s.search(n);signal.alarm(0)
  print((p,a,q,b,phase,bits),r,flush=True)
 except TimeoutError:
  signal.alarm(0);print((p,a,q,b,phase,bits),'INCOMPLETE timeout',flush=True)
