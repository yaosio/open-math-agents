from itertools import product
G=[]
for a,b,c in product(range(1,11),repeat=3):
 z=10-a-b-c
 if z>=0 and a<=b<=c and all(x>=4 and x%2==0 for x in (a+b,b+c,c+a)):G.append((z,a,b,c))
G.sort(key=lambda x:x[1:])
assert G==[(3,1,3,3),(1,1,3,5),(4,2,2,2),(2,2,2,4),(0,2,2,6),(0,2,4,4),(1,3,3,3)]
expected=set()
for t,(z,a,b,c) in enumerate(G):
 for v in product(range(z+1),range(a//2+1),range(b//2+1),range(c//2+1)):
  if sum(v)%2==0 or a%2:expected.add((t,0,*v))
 for r in (1,2,4):expected.add((t,r,0,0,0,0))
for fname in ('a50-t10-rank7-joint-screen3.out','a50-t10-rank7-joint-screen4.out'):
 L={};bad=0
 for line in open(fname):
  a=line.split();key=tuple(map(int,a[1:7]));assert key not in L;L[key]=a[0];bad+=a[0]=='BAD'
  if a[0]=='BAD':
   d=int(a[7]);basis=list(map(int,a[8:]));assert len(basis)==d
   t=key[0];sizes=G[t];masks=[];p=0
   for n in sizes:masks.append(((1<<n)-1)<<p);p+=n
   for x in basis:
    ps=[(x&m).bit_count()%2 for m in masks[1:]]
    assert len(set(ps))==1 and 0<x<1024
   q={0}
   for x in basis+[1023]:q|={a^x for a in q}
   assert len(q)==1<<(d+1)
 assert set(L)==expected
 print(fname,'complete',len(L),'bad',bad,'live',len(L)-bad)
