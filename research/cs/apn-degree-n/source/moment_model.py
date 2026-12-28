"""Exact symbolic fourth-moment model. Not an actual code or APN table."""
from math import comb
from collections import Counter
for n in range(4,15,2):
 q=1<<n; Q=1<<(n//2)
 x=(q-1)*(q-8)//12
 assert 12*x==(q-1)*(q-8)
 y=3*x
 z=q*(q//2-1)-4*x
 weights=Counter({0:1,q:1,q//2:2*(q-1)+2*y})
 for W,count in [(2*Q,x),(Q,z),(Q-2,q*(q+Q)//4),(Q+2,q*(q-Q)//4)]:
  weights[(q-W)//2]+=count
  weights[(q+W)//2]+=count
 assert sum(weights.values())==2*q*q
 assert sum(v for k,v in weights.items() if k%2)==q*q
 assert sum(v*(q-2*k)**2 for k,v in weights.items())==2*q**3
 assert sum(v*(q-2*k)**4 for k,v in weights.items())==2*q*q*(3*q*q-2*q)
 print('n',n,'T',x,'L',q*(q-1)-12*x,'all moments pass',flush=True)
 # Exact MacWilliams check: diagnostic only because not every nonnegative
 # integral weight enumerator is realized by a code.
 ks={i:[1,q-2*i] for i in weights}
 check=min(q,1024) if n<=10 else 50
 invalid=[]
 for j in range(check+1):
  if j>=2:
   for i,v in ks.items():
    num=(q-2*i)*v[-1]-(q-j+2)*v[-2]; assert num%j==0
    v.append(num//j)
  B=sum(weights[i]*v[j] for i,v in ks.items())
  if B<0 or B%(2*q*q): invalid.append((j,'negative' if B<0 else 'nonintegral'))
  if j in (2,4):assert B==0
 print('checked degrees through',check,'invalid',invalid[:8],flush=True)
