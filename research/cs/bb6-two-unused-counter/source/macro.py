"""Two-stack exact simulator and Skelet26 unchanged D-phase shortcut.
A/D/E/F single transitions. B/C scan runs in one bulk step.
D(n,a,m) has left blocks digit0000, head/right 101a then 1digit pairs LSB-first.
The D-inc macro only uses the unchanged A/B/C/D states.
"""
T=[[(1,1,1),(1,-1,3)],[(1,1,2),(0,1,1)],[(1,-1,0),(1,1,2)],[(1,-1,4),(0,-1,0)],[(1,-1,5),None],[(1,-1,2),None]]
def step(q,l,r):
 x=T[q][r&1]
 if x is None:return None
 b,d,q=x
 if d==1:return q,(l<<1)|b,r>>1
 return q,l>>1,((r&~1)|b)<<1|(l&1)
def bulk(q,l,r):
 if q in (1,2) and r&1:
  k=(r^(r+1)).bit_length()-1
  return q,(l<<k)|(((1<<k)-1) if q==2 else 0),r>>k,k
 c=step(q,l,r)
 return (*c,1) if c is not None else None
def L(n):
 v=0;i=4
 while n:
  v|=(n&1)<<i;n>>=1;i+=5
 return v
def R(m):
 assert m>0
 v=0;i=0
 while m:
  v|=(1+2*(m&1))<<i;m>>=1;i+=2
 return v
def enc(n,a,m):return 3,L(n)>>1,(5+8*a+(R(m)<<4))<<1 | (L(n)&1)
def dec(q,l,r):
 if q!=3:return None
 l=(l<<1)|(r&1);r>>=1
 if r&7!=5:return None
 a=(r>>3)&1;r>>=4
 if not r:return None
 m=0;i=0
 while r:
  if r&1!=1:return None
  m|=((r>>1)&1)<<i;r>>=2;i+=1
 if m==0 or m.bit_length()!=i:return None
 n=0;i=0
 while l:
  if l&15:return None
  n|=((l>>4)&1)<<i;l>>=5;i+=1
 return n,a,m
def show(q,l,r):
 return f'{l:b}'+' '+str(q)+' '+f'{r:b}'[::-1]
def macro(c):
 z=dec(*c)
 if z:
  n,a,m=z;g=(1<<m.bit_length())-1-m
  if g:return enc(n+g,a,m+g),g
 b=bulk(*c)
 if b is None:return None,0
 return b[:3],0
def testinc():
 # Compare actual transitions until D counter configuration recurs.
 for n in range(80):
  for a in range(2):
   for m in range(1,80):
    if m&(m+1)==0:continue
    c=enc(n,a,m);target=enc(n+1,a,m+1)
    for _ in range(1000):
     c=step(*c)
     assert c is not None
     if c==target:break
    else:raise AssertionError((n,a,m,c,target))
 print('D increment verified over explicit small grid')
if __name__=='__main__':
 testinc()
 c=(0,0,0);mac=0;inc=0;cnt=0
 for i in range(2000000):
  z=dec(*c)
  if z and (z[0]==0 or z[2]&(z[2]+1)==0):
   cnt+=1
   if cnt<=100 or cnt%1000==0:print('D',cnt,tuple((v if v.bit_length()<80 else ('bits',v.bit_length(),v%1024)) for v in z),flush=True)
  c,g=macro(c)
  if c is None:print('HALT index',i);break
  mac+=1;inc+=g
  if i%100000==0:print('progress',i,'phase skips',inc.bit_length(),'tape',max(c[1].bit_length(),c[2].bit_length()),flush=True)
 print('final',mac,inc.bit_length(),show(*c)[:500])
