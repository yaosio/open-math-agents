from target import *
from g_target import G
from collections import Counter
import signal

def cheap(E,n,k):
 if E[k]<n:return True
 if n==0:return False
 t=0;u=n
 while u%3==0:u//=3;t+=1
 return k<3*t or G(k-3*t)<u
class Shared(Search):
 def __init__(self,K):super().__init__(K);self.greject=0
 def reach(self,n,k):
  if n>0 and 0<=k<len(self.E) and cheap(self.E,n,k):self.greject+=1;return False
  return super().reach(n,k)
if __name__=='__main__':
 hi=int(sys.argv[1]);lo=int(sys.argv[2]) if len(sys.argv)>2 else 45;s=Shared(2*hi-1);tot=time.perf_counter();last=lo-1
 def alarm(*_):raise TimeoutError
 signal.signal(signal.SIGALRM,alarm)
 for n in range(lo,hi+1):
  t=time.perf_counter();b=len(s.dag);signal.alarm(40)
  try:r=s.reach(2**n,2*n-1)
  except TimeoutError:r=None
  finally:signal.alarm(0)
  print(n,'result',r,'new',len(s.dag)-b,'total DAG',len(s.dag),'unique',len(s.max_false),'seconds',round(time.perf_counter()-t,3),flush=True)
  if r is not False:break
  last=n
 print('total time',time.perf_counter()-tot,'last',last,flush=True)
 json.dump({'E':s.E,'lo':lo,'hi':last,'dag':[[a,b,v] for (a,b),v in s.dag.items()],'factorizations':list(s.factorizations.items()),'max_false':s.max_false},open(f'intcomplexity/shared-{lo}-{last}.json','w'))
