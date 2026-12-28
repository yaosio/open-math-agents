from phase import *
def nextD(n,k,a=0,cap=10000):
 c=enc(n,a,(1<<k)-1)
 steps=0
 for i in range(cap):
  c,t,g=macro_step(c);steps+=t
  if c is None:return ('halt',i,steps)
  d=dec(*c)
  if d:
   return (*d,steps,i+1)
 return ('miss',cap,steps)
def nextOverflow(n,k,a=0):
 c=enc(n,a,(1<<k)-1)
 t=0
 for i in range(20000):
  c,s,g=macro_step(c);t+=s
  if c is None:return ('halt',i,t)
  d=dec(*c)
  if d and d[2]&(d[2]+1)==0:return d[0],d[1],d[2].bit_length(),t,i+1
 return ('miss',i,t)
if __name__=='__main__':
 for k in (6,7,8,10):
  print('k',k)
  for n in [0,1,2,3,5,7,9,11,15,23,31,47,63]:
   if n>=1<<k:continue
   j=((n+1)&-(n+1)).bit_length()-1
   d=nextD(n,k);o=nextOverflow(n,k)
   print(n,'j',j,'next',d,'overflow',o)
