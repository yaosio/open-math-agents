"""Generic odd-alphabet corridor. For alphabet Q odd>=5 take
a=(Q+1)/2, m=Q-2. For every r>=0, N=m*(r+3)+2, there are
m+2 distinct free twisted-difference necklaces, dual voltages ±a."""
import itertools
def canon(d):return min(d[i:]+d[:i]for i in range(len(d)))
def path(Q,r):
 a=(Q+1)//2;m=Q-2;z=[0]*r;b=z+[0,0,a];A=[0,0]+b
 D=z+[a,-a%Q,a];C=b+[-a%Q,a];E=D+[-a%Q,a]
 return [A+b*(m-1)]+[C+D*j+b*(m-1-j)for j in range(m)]+[E+D*(m-1)]
def heads(s,Q):
 for i in range(len(s)):
  d=s[i:]+s[:i]
  for v in (Q//2,(Q+1)//2):
   e=[(d[0]-v)%Q,(d[1]+v)%Q]+d[2:]
   yield canon(e),v
def verify(Q,r):
 p=path(Q,r);assert len(p)==Q
 assert len(set(map(lambda x:tuple(canon(x)),p)))==Q
 for i,s in enumerate(p):
  assert len(s)==(Q-2)*(r+3)+2 and sum(s)%Q==Q-1
  w=[-sum(s[:j+1])%Q for j in range(len(s))]
  a=(Q+1)//2
  assert set(range(Q))-{a}<=set(w) and w.index((a-1)%Q)<w.index((a+1)%Q)
  assert sum(x!=0 for x in s)==Q-2+2*i
  if i+1<len(p):
   v={v for d,v in heads(s,Q)if d==canon(p[i+1])}
   assert v=={Q//2,(Q+1)//2}
for Q in (5,7,9,11,13,15):
 for r in range(5):verify(Q,r)
print('verified exact generalized patterns Q=5,7,9,11,13,15 and r=0..4')
