"""Exact necessary union of U full-six masks over heavy cases and
independently feasible O profiles, using all verified component guards."""
from itertools import product,permutations
from collections import defaultdict,Counter
from pathlib import Path
P=list(product(range(3),repeat=3));dist=lambda a,b:sum(x!=y for x,y in zip(a,b));H={0,4,8}
U=[i for i,p in enumerate(P) if all(dist(p,P[h])>=2 for h in H)]
O=sorted(set(range(27))-set(U)-H);assert len(U)==len(O)==12
def bits(s):
 while s:b=s&-s;s^=b;yield b.bit_length()-1
def pack(t):return sum(((1<<v)-1)<<(2*i) for i,v in enumerate(t))
S=[0]*4096
for m in range(4096):
 n=((1<<12)-1)^m;t=n
 while True:
  S[m]|=1<<(m|t)
  if not t:break
  t=(t-1)&n
ALL=(1<<4096)-1
G=[]
for p in permutations(range(3)):
 for f,b in product((0,1),repeat=2):
  def g(i):
   x,y,z=P[i]
   if f and x:x=3-x
   if b:y,z=z,y
   return P.index((x,p[y],p[z]))
  G.append([U.index(g(v)) for v in U])
assert len(G)==24
def profiles(d,n):
 if not n:
  if not d:yield ()
  return
 for a in range(min(d,2)+1):
  for t in profiles(d-a,n-1):yield (2-a,)+t
for mass in (56,57,58):
 cases=[]
 for l in Path('../scratch-cache/heavy-triple-covered-capacity-s3-survivors.txt').read_text().splitlines():
  h,*_=l.split(':');_,a,b=h.split()
  if int(b)>=79-mass:cases.append(int(a))
 bad=defaultdict(set)
 for l in Path(f'../scratch-cache/heavy-case-covered-profiles{mass}.log').read_text().splitlines():
  if l.startswith('bad '):
   _,c,*v=l.split();bad[int(c)].add(tuple(map(int,v)))
 guards=defaultdict(list)
 for l in Path(f'../scratch-cache/heavy-six-component-cover-minimal{mass}.log').read_text().splitlines():
  if l.startswith('guard '):
   _,c,m,q=l.split();guards[int(c)].append((int(m),int(q)))
 anymask=0
 for c,r in enumerate(cases):
  for t in profiles(mass-55,12):
   if sum(t[:6])>r or t in bad[c]:continue
   q=pack(t);forbid=0
   for m,v in guards[c]:
    if q&v==v:forbid|=S[m]
   anymask|=ALL^forbid
  if anymask==ALL:break
 closure=0
 for m in bits(anymask):
  for g in G:closure|=1<<sum(1<<g[i] for i in bits(m))
 print('mass',mass,'surviving masks',closure.bit_count(),'excluded',4096-closure.bit_count())
 # Only relevant masks obey prior full6 component geometry and occur in
 # fixed complement profile search; actual profile pruning separately.
 Path(f'../scratch-cache/heavy-component-mask-allowed{mass}.txt').write_text('\n'.join(map(str,bits(closure)))+'\n')
