from phase import *
def cls(x):
 if x==0:return 0,0
 s=(4-((x&-x).bit_length()-1)%5)%5
 y=x<<s
 h,k,n=parse(y)
 if h:return None
 return s,n
def start(s,n,a,m):return rawenc(L(n)>>s,a,m)
def nxt(s,n,a,m,cap=2000):
 j=((n&-n).bit_length()-1)
 b=(1<<m.bit_length())-1-m
 g=(1<<j)-1
 if b<g:return ('short',b,g)
 # Fill low j digit blocks using exact phase; normal skip when g>0.
 c=start(s,n,a,m)
 if g:
  cc,gg,t=skip(c)
  assert gg==g,(s,n,a,m,gg,g,rawD(c))
  c=cc
 # Record first pure-shift D after reset. Ignore initial state of full low digits.
 for i in range(cap):
  c,t,gg=macro_step(c)
  if c is None:return ('halt',i)
  r=rawD(c)
  if r:
   q=cls(r[0])
   if q:return (q[0],q[1],r[1],r[2],i+1)
 return ('miss',i)
if __name__=='__main__':
 for s in (1,4):
  for j in range(5):
   for a in (0,1):
    for n1 in (0,1,2,3):
     n=(2*n1+1)<<j
     z=nxt(s,n,a,128)
     print('s,j,a,high',s,j,a,n1,'=>',z)
