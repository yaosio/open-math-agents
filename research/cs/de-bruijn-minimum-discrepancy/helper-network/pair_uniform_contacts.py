from symbolic_core_catalogue import *
from attach_exceptions import *
from core.db_A_pair_gadget import gadget
def contact(N,w):
 # B at phase t=n-w-1 (initial zeros gone, head=3).
 # Its word is 3^(w+1) 1^(n-w-1).
 v=(3,)*(w+1)+(1,)*(N-w-1)
 u=(4,)+v[1:]
 g,status=gadget(N,w);assert status=='ok';z=g['buffers'][encode(v)]
 assert z==(2,1,1,1,0),(N,w,z)
 zz=list(z);zz[(v[0]+1)%5]+=1;zz[(u[0]+1)%5]-=1
 assert tuple(zz)==(1,1,1,1,1)
 assert key(v)!=key(u)
 return u
def normalized(N,w):
 a=N-3*w-2;v=N-w-1
 if a>=0:return (1,)*a+(0,)+(4,)*w+(2,)*(2*w+1)
 return (4,)*(N-2*w-1)+(2,)*v+(1,)+(0,)*(-a-1)
def test():
 for N in range(12,51):
  h=N//2;end=h-2 if N%2==0 else h;baseN=5 if end%2==0 else 7
  for w in range(baseN//2+1,end+1,2):
   u=contact(N,w);W=normalized(N,w)
   assert W in normalized_sources(key(u)),(N,w,W)
   if (N-3*w-2)>=3 or (N-3*w-2)<=-3:
    b=(3,)+W[1:]
    assert free(b)
    A=word_source(b);assert A is not None
    if N-3*w-2>=3:
     j=b.index(4,1);v=b[:j]+(0,)+b[j+1:]
    else:
     j=b.index(2,1);v=b[:j]+(1,)+b[j+1:]
    assert word_source(v)is not None and min(v.count(x)for x in(0,1,2))>=2,(N,w,W,b,v)
  if N%10==0:print(N,'all paired gadgets have explicit uniform forced contact',flush=True)
 print('verified finite formula controls',flush=True)
if __name__=='__main__':test()
