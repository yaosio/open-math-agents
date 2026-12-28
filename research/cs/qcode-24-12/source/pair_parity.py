#!/usr/bin/env python3
"""Degree constraint from divided square in GF(2) group algebra.
Q(M) = parity unordered pair-sum multiplicities, n mod2 with zero corrected.
For H even, M in augmentation I^3. Q(M) degree<=5; degree-5 term
dual to divided square of cubic polar form q0. Q384 q0 has linear factor,
so degree<=4; Q448 leading degree5 involves only radical coordinates.
Consequently the l-dependent ANF has total degree<=4.
"""
def anf(a):
 a=list(a);m=(len(a)).bit_length()-1
 for i in range(m):
  for j in range(1<<m):
   if j>>i&1:a[j]^=a[j^(1<<i)]
 return a
def degrees(a,r):
 return tuple(a[j] for j in range(len(a)) if j.bit_count()==r)
def h4():
 from q384_parseval import cases,values,Q,sg
 for idx in (1,2):
  T,x,P=cases[idx];a=next(iter(values(T,x,0,True)))
  def n(v,p,zero):
   a=[]
   for l in range(32):
    q=20+2*sum((-1 if p>>i&1 else 1)*sg(l,t) for i,t in enumerate(T))
    if x!=-1:q+=2*sg(l,16+x)
    q+=sum((c-16*zero)*sg(l,16+y) for c,y in zip(v,Q))
    assert q%16==0
    n=q//16-3*(zero and l==0);assert 0<=n<=2
    a.append((n%2)^(zero and l==0))
   return anf(a)
  z=n(a,0,True);assert not any(degrees(z,5))
  print('384',idx,'base4',degrees(z,4),'base3',degrees(z,3),flush=True)
  for p in P:
   B=values(T,x,p,False);D=[(v,n(v,p,False)) for v in B]
   D=[(v,f) for v,f in D if not any(degrees(f,5)) and degrees(f,4)==degrees(z,4)]
   print('p',p,'allowed',len(D),'degree3diff',len({tuple(a^b for a,b in zip(degrees(f,3),degrees(z,3))) for v,f in D}),flush=True)
def h448():
 from q448_spectra import cases,spectra,W,sg
 for idx,(T,off) in enumerate(cases):
  P=sorted({sum(((-sg(h,z)+1)//2)<<i for i,z in enumerate(off)) for h in range(32)})
  def n(v,p,zero):
   a=[]
   for l in range(64):
    u=l&7;k=l>>3
    q=20+2*sum((-1 if p>>i&1 else 1)*sg(u,x)*sg(k,y) for i,(x,y) in enumerate(T))+sum((c-8*zero)*sg(u,x)*sg(k,y) for c,(x,y) in zip(v,W))
    assert q%16==0;n=q//16-3*(zero and l==0);assert 0<=n<=2
    a.append((n%2)^(zero and l==0))
   return anf(a)
  for a in sorted(spectra(T,True)):
   z=n(a,0,True)
   if any(degrees(z,5)) or any(degrees(z,6)):
    print('448',idx,a,'base impossible');continue
   c=[]
   for p in P:
    B=spectra(T,False,p);D=[(v,n(v,p,False)) for v in B]
    D=[(v,f) for v,f in D if not any(degrees(f,5)) and not any(degrees(f,6)) and degrees(f,4)==degrees(z,4)]
    c.append((p,len(D),len({tuple(a^b for a,b in zip(degrees(f,3),degrees(z,3))) for v,f in D})))
   print('448',idx,a,'filter',c,flush=True)
if __name__=='__main__':
 import sys
 if sys.argv[1]=='384':h4()
 else:h448()
