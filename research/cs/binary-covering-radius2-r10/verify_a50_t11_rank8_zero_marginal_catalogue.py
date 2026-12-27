from itertools import product
import json
B=[3,5,9,17];X=[0]
for b in B:X += [x^b for x in X]
def sign(x):return 1-2*(x.bit_count()%2)
# Derive permitted weight-four pairs directly from original two Walsh square conditions.
opts=[]
for Wa in (2,6,10,14):
 for Wb in (2,6,10,14):
  a=(Wa*Wa-2*3*3-46)//2;b=(Wb*Wb-2*3*3-46)//2
  if abs(a+b)>36 or abs(a-b)>128 or (a+b-36)%4 or (a-b-128)%4:continue
  u,v=(a+b)//2,(a-b)//2
  if v<-16:continue # two rows each weight20 imply xor at most40
  opts.append((u,v))
idx=[i for i,x in enumerate(X)if x.bit_count()==4];out=set();raw=0
for ch in product(sorted(set(opts)),repeat=5):
 W=[(18,64)]+[(2,24)if X[i].bit_count()==2 else None for i in range(1,16)]
 for i,v in zip(idx,ch):W[i]=v
 if all(all((z:=sum(w[j]*sign(i&u)for i,w in enumerate(W)))>=0 and z%16==0 for u in range(16))for j in range(2)):
  out.add(tuple(sorted(ch)));raw+=1
D=json.load(open('a50-t11-rank8-zero-5-5-marginals.json'));expected={tuple(sorted(map(tuple,ch)))for ch,H in D}
assert out==expected
for ch,H in D:
 W=[(18,64)]+[(2,24)if X[i].bit_count()==2 else None for i in range(1,16)]
 for i,v in zip(idx,ch):W[i]=v
 assert all(sum(w[j]*sign(i&u)for i,w in enumerate(W))==16*H[j][u]for j in range(2)for u in range(16))
print('PASS',len(opts),'options',raw,'labelled pairs',len(out),'marginal orbits')
