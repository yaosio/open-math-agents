"""Sound WLOG propagation for a lex-min 100-code with a chosen protected anchor.
No assumption of existence: results are conditional. An early allowed word
must be selected if it has no possible earlier/protected blocker, no compatible
pair of possible later blockers, and fewer than100 possible earlier/protected words."""
from itertools import product,combinations
W=list(product(range(3),repeat=7));N=len(W);ix={w:i for i,w in enumerate(W)};ALL=(1<<N)-1
B=[]
for w in W:
 z=0
 for k in (1,2):
  for T in combinations(range(7),k):
   for v in product(*[[a for a in range(3) if a!=w[j]] for j in T]):
    u=list(w)
    for j,a in zip(T,v):u[j]=a
    z|=1<<ix[tuple(u)]
 B.append(z)
A=[[0,13,42,61,75],[0,13,32,42,75],[0,13,42,62,75],[0,13,42,47,61],[0,13,42,62,73]]
def bits(z):
 while z:
  b=z&-z;x=b.bit_length()-1;yield x;z-=b
for a in A:
 protected=sum(1<<x for x in a);forced=protected;allow=ALL
 for x in a:allow&=~B[x]
 steps=[];hist={};single=[]
 while True:
  changed=False;hist={};single=[]
  for x in bits(allow&~forced):
   prior=(1<<(x+1))-1
   if ((allow&prior)|protected).bit_count()>=100:break
   p=B[x]&allow
   if p&(prior|protected):continue
   count=0;pair=None
   for y in bits(p):
    z=p&~B[y]&~((1<<(y+1))-1)
    count+=z.bit_count()
    if z:pair=(y,(z&-z).bit_length()-1)
   hist[count]=hist.get(count,0)+1
   if count==1:single.append((x,pair))
   if count==0:
    forced|=1<<x;allow&=~B[x];steps.append(x);changed=True;break
  if not changed:break
 print('anchor',a,'new forced',steps,'remaining',allow.bit_count(),'early no-earlier-blockers hist',sorted(hist.items()),'unique pair',single)
