from verify_astra_rank8_radical import *
# independent exact reconstruction including all 60/66 equality types and possible occupancy pairs.
x=[t for t in data['live']if t[0]==68];d=json.load(open('astra-rank8-D68-cosets.json'));assert not d['live']
expected=set()
for t in x:
 n=t[-1];assert 4 not in n
 if any(mask.bit_count()%2 and all((v>=10 if mask>>j&1 else v==0 or v>=14)for j,v in enumerate(n))for mask in range(16)):
  expected.add((key(t),0,0,66))
 for i in range(1,4):
  a=(0,i);b=tuple(j for j in range(1,4)if j!=i)
  for kind in (60,66):
   ranks=[(2,6),(6,2)]if kind==60 else[(4,4),(8,8)]
   allowed=False
   for same,opp in ((a,b),(b,a)):
    for r in (0,8):
     if any(not(n[j]==0 or n[j]>=14)if r==0 else n[j]<10 for j in same):continue
     for u,v in ranks:
      if n[opp[0]]<u+2 or n[opp[1]]<v+2:continue
      if u==2 and n[opp[0]]in(6,8) or v==2 and n[opp[1]]in(6,8):continue
      allowed=True
   if allowed:
    for p0 in ((28,32,34)if kind==60 else(30,)):expected.add((key(t),i,kind,p0))
seen=set()
for t,i,kind,p0,y in d['excluded']:
 k=(key(t),i,kind,p0);assert k in expected and k not in seen;seen.add(k)
 allow=(0,i)if i else(0,);b,cols,n=prep(t,allow);pc=[p0,0,0,0]
 if i:pc[i]=66-p0
 b+=pc
 def pat():
  for c in cols:yield c+[c[25]*j for j in c[:4]]
 if y is None:assert next(pat(),None)is None
 else:
  assert len(y)==len(b)and sum(a*z for a,z in zip(y,b))<0
  assert all(sum(a*z for a,z in zip(y,c))>=0 for c in pat())
assert seen==expected
print('PASS D68',len(seen),'exact certificates, every case excluded')
