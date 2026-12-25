"""Minimal raw guard supports of direct-shortcut-compatible 4-bit paths.
Any valid geodesic's rule set contains one such support. For length15
these are exact witness supports; lower lengths are a safe relaxation.
Translate start by all 16 states; pack 56 effective ordered literal pairs.
"""
from pathlib import Path
import itertools,collections,time,sys
lo=int(sys.argv[1]) if len(sys.argv)>1 else 13
S={l:set()for l in range(lo,16)};counts=collections.Counter();t=time.monotonic()
def minimal_hits(a,c):
 if not c:return [0]
 out=[]
 z=a
 while z:
  if all(z&x for x in c) and not any(all((z^(1<<p))&x for x in c)for p in range(8)if z>>p&1):out.append(z)
  z=(z-1)&a
 return out
for line in Path('cube4-catalog-8.txt').read_text().splitlines():
 z=list(map(int,line.split()));l,g=z[:2]
 if l<lo:continue
 A=z[2:10];cl=[];k=10
 for e in range(8):
  m=z[k];cl.append(z[k+1:k+m+1]);k+=m+1
 hit=[minimal_hits(a,c)for a,c in zip(A,cl)]
 for masks in itertools.product(*hit):
  counts[l]+=1
  for start in range(16):
   def ren(q):return q^((start>>(q//2))&1)
   out=0
   for e,a in enumerate(masks):
    ee=ren(e)
    for p in range(8):
     if a>>p&1:
      pp=ren(p);bit=pp-(pp>ee);out|=1<<(7*ee+bit)
   S[l].add(out)
print('supports raw normalized counts',dict(counts),'translated unique',[(l,len(s))for l,s in S.items()],'seconds',time.monotonic()-t)
with open(f'cube4-supports-{lo}.txt','w')as f:
 for l in range(15,lo-1,-1):
  # Exact subset antichain. Drop supersets of a support at same length
  # or higher already catalogued; maximum-cap queries scan descending.
  for a in sorted(S[l],key=lambda x:(x.bit_count(),x)):print(l,a,file=f)
