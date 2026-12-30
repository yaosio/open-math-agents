"""All attainable Fourier energies for 100 points, given exact residues.
For support7 encode exact domain of quotient above CRT base in a prefix
complement; no statistical assumptions or distance conditions needed.
"""
from collections import defaultdict,Counter
from itertools import product
D={18:defaultdict(set),36:defaultdict(set)}
for a in range(101):
 for b in range(101-a):
  c=100-a-b;u=a-c;v=b-c;f=(u*u-u*v+v*v-1)//3
  for m in D:D[m][u%m,v%m].add(f)
assert len(D[18])==108 and len(D[36])==432
for mod in D:
 bits=10 if mod==18 else 9;period=6 if mod==18 else 12;radix=2 if mod==18 else 4
 k=7;iv=pow(pow(2,k,9),-1,9);count=0;maxgap=0
 def crt(a4,a9):return next(a for a in range(mod) if a%radix==a4 and a%9==a9)
 def bad_prefix(A,depth=0,mask=0,sub=0):
  if not A:
   yield mask,sub;return
  if depth==bits:return
  bit=1<<(bits-1-depth)
  yield from bad_prefix({x for x in A if not x&bit},depth+1,mask|bit,sub)
  yield from bad_prefix({x for x in A if x&bit},depth+1,mask|bit,sub|bit)
 for A,B,r in product(range(3),range(9),range(radix*radix)):
  a=-(1-3*A);b=B
  u=(a+b)*iv%9;v=2*b*iv%9;n=(u*u-u*v+v*v)%9;q=2*((n-1)//3)%3
  aa=r%radix;bb=r//radix
  if mod==18:base=([9,5,1] if not(aa or bb) else [0,2,4])[q]
  else:base={0:[9,5,1],1:[0,8,4],3:[6,2,10]}[(aa*aa-aa*bb+bb*bb)%4][q]
  L=D[mod][crt(aa,u),crt(bb,v)]
  assert all(x>=base and (x-base)%period==0 for x in L)
  allowed={(x-base)//period for x in L};assert all(0<=x<1<<bits for x in allowed)
  rows=list(bad_prefix(allowed))
  assert all((x in allowed)==(not any(x&m==s for m,s in rows)) for x in range(1<<bits))
  for mask,sub in rows:print('bad',mod,A,B,r,mask,sub);count+=1
 print('modulus',mod,'exact domain prefix rows',count,'allowed size min/max',min(map(len,D[mod].values())),max(map(len,D[mod].values())))
