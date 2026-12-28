"""Balanced affine transport composition: exact C,S,D with fewer big-int updates."""
from math import gcd
from time import monotonic
from pathlib import Path
import hashlib,json
from multipliers import run
def compose(x,y):
 s,d=x;u,v=y
 return s+d*u,d*v
def balanced(R,C,start,L):
 # Online binary tree, preserving chronological order.
 levels=[];adds=0
 def push(pair):
  k=0
  while k<len(levels) and levels[k] is not None:
   pair=compose(levels[k],pair);levels[k]=None;k+=1
  if k==len(levels):levels.append(pair)
  else:levels[k]=pair
 for i in range(start,start+L):
  g=gcd(C,i)
  if g==1:C+=i+R;adds+=1
  else:C//=g;push((adds,g));adds=0
 if adds:push((adds,1))
 z=(0,1)
 for pair in reversed(levels):
  if pair is not None:z=compose(z,pair)
 return C,*z
if __name__=='__main__':
 d=json.loads(Path('gcdloop/results/certificate-16384.json').read_text());cert=d['certificates']
 # Same 50 widely spaced cases, same exact outputs.
 sample=cert[::15];t=monotonic();orig=[run(R,y,2048,L) for R,y,L,*_ in sample];a=monotonic()-t
 t=monotonic();fast=[balanced(R,y,2048,L) for R,y,L,*_ in sample];b=monotonic()-t
 assert orig==fast
 print('same',len(sample),'exact C,S,D',a,b,'speedup',a/b,flush=True)
 t=monotonic();min_bound=None;max_r=None
 for R,y,L,bh,db,vb,dh in cert:
  C,S,D=balanced(R,y,2048,L);b=int(bh,16);value=(S*b)%D+6*b
  assert D.bit_length()==db and value.bit_length()==vb and hashlib.sha256(hex(D).encode()).hexdigest()==dh
  assert (1<<16384)*value<D
  bound=(D-1)//value
  if min_bound is None or bound<min_bound:min_bound=bound;max_r=(R,y,L)
 print('balanced replay',len(cert),'all exact certificates pass',monotonic()-t,'floor log2 largest common N',min_bound.bit_length()-1,'limiting seed',max_r,'SHA256 hex bound',hashlib.sha256(hex(min_bound).encode()).hexdigest(),flush=True)
