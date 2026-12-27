# Heuristic only. Affine codimension-three flat flips (minimum words RM(3,8)).
import random,itertools,math
rng=random.Random(1)
q=0
for x in range(256):
 y=[(x>>(2*i)&3)==3 for i in range(4)]
 if sum(y)*(sum(y)-1)//2%2:q|=1<<x
print('quartic weight',q.bit_count(),flush=True)
chars=[sum(1<<x for x in range(256) if (a&x).bit_count()%2) for a in range(256)]
best=256
for restart in range(20):
 f=q
 if restart:
  for _ in range(20):
   a,b,c=rng.sample(range(1,256),3)
   f^=chars[a]&chars[b]&chars[c]
 for step in range(100000):
  a,b,c=rng.sample(range(1,256),3)
  if a^b==c:continue
  mask=((chars[a]^(-1 if rng.randrange(2) else 0))&(chars[b]^(-1 if rng.randrange(2) else 0))&(chars[c]^(-1 if rng.randrange(2) else 0)))&((1<<256)-1)
  g=f^mask
  delta=g.bit_count()-f.bit_count()
  T=5*(1-step/100000)+0.1
  if delta<=0 or rng.random()<math.exp(-delta/T):f=g
  if f.bit_count()<best:
   best=f.bit_count(); print('best',best,hex(f),flush=True)
