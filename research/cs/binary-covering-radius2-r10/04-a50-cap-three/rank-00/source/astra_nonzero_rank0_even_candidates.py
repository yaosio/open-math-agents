from astra_rank_bounds_cap16_rmweights import rmweight
from math import comb
from collections import Counter,defaultdict
import json
E=lambda t:2*t*t-24
def even_hist(d,W2,D):
 # b=sign sum of (-1)^(t/2); sign is affine.
 for b in (-512,0,512):
  for n8 in range(30):
   # W2=256+16d+n0+10n6+45n8, n0=16(d-4)+3b/8+2n6+3n8
   n6,r=divmod(W2-(192+32*d+3*b//8+48*n8),12)
   if r or n6<0:continue
   n0=16*(d-4)+3*b//8+2*n6+3*n8
   n2=(512-b)//2-n6;n4=(512+b)//2-n0-n8
   if min(n0,n2,n4)<0:continue
   f=n0+n8
   if not rmweight(f,9,5)or 0<f<16 or 16<f<24:continue
   # exact identities using first and second moments
   assert sum(E(t)*c for t,c in [(0,n0),(2,n2),(4,n4),(6,n6),(8,n8)])==-512*d
   assert sum(E(t)**2*c for t,c in [(0,n0),(2,n2),(4,n4),(6,n6),(8,n8)])==256*W2
   yield b,n0,n2,n4,n6,n8
x=json.load(open('astra-nonzero-rank0-local.json'))['live'];cnt=Counter();out=[]
for d,D,t,_ in x:
 W2=4*(202+2*D)-t[-1]
 for ev in even_hist(d,W2,D):
  cnt[ev[0]]+=1;out.append([d,D,t,ev])
print('total',len(out),cnt)
json.dump(out,open('astra-nonzero-rank0-even-candidates.json','w'))
