from itertools import product
# Three independent characters: two coloops of D, plus constant-on-D character.
# Direct exact enumeration, no shared code or histogram pruning.
for g1,g2 in product(range(2),repeat=2):
 opts=[]
 for v in range(1,8):
  k=(v&3).bit_count();g=((v&1)*g1+((v>>1)&1)*g2+((v>>2)&1))%2;x=12-2*k
  opts.append([w*w//2-x*x-23 for w in range(0,17,2) if w%4==(0 if g else 2) and abs(w*w//2-x*x-23)<=59])
 n=0
 for a in product(*opts):
  n+=1
  hist=[59+sum(x*(1-2*((u&v).bit_count()%2)) for u,x in enumerate(a,1)) for v in range(8)]
  assert any(x<0 or x%8 for x in hist)
 print('PASS',g1,g2,n,'no nonnegative integral histogram')
