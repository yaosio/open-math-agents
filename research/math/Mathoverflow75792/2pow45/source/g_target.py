from target import *
import collections

def G(k):
 if k<=6:return [1,1,2,2,4,5,8][k]
 a=k//3;r=k%3
 h=2*3**(a-1)+2 if r==0 else 3**a+1 if r==1 else 4*3**(a-1)+4
 return max(2**(k//2) if k%2==0 else 0,h)
def cheap(E,n,k):
 if E[k]<n:return True
 t=0;u=n
 while t<5 and u%3==0:u//=3;t+=1
 return u%3!=0 and (k<3*t or G(k-3*t)<u)
class GSearch(Search):
 def __init__(self,K):super().__init__(K);self.greject=0
 def reach(self,n,k):
  if n>0 and 0<=k<len(self.E) and cheap(self.E,n,k):self.greject+=1;return False
  return super().reach(n,k)
if __name__=='__main__':
 s=GSearch(89);t=time.perf_counter();r=s.reach(2**45,89);print('G',r,'dag',len(s.dag),'unique',len(s.max_false),'primes',len({p for fs in s.factorizations.values() for p in fs}),'branches',s.add_branches+s.mul_branches,'reject',s.greject,'time',time.perf_counter()-t,flush=True)
 json.dump({'E':s.E,'dag':[[a,b,v] for (a,b),v in s.dag.items()],'factorizations':list(s.factorizations.items()),'max_false':s.max_false},open('intcomplexity/gtarget45.json','w'))
 print('violating small sum condition',[(n,k) for n,k in s.max_false.items() if not(4+s.E[max(0,k-4)]<n)])
