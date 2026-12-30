"""Exact heavy-prefix geometry independent of SAT. Heavy fibers >=7
cannot be adjacent, cap adjacent nonheavy <=2, any parity plane cap4.
Use all 3-prefix geometries and relaxed capacity upper counts."""
from itertools import product,combinations
from collections import Counter
W=list(product(range(3),repeat=3));I={v:i for i,v in enumerate(W)};D=lambda a,b:sum(x!=y for x,y in zip(a,b))
A=[sum(1<<j for j,v in enumerate(W) if D(w,v)>=2) for w in W]
B=[sum(1<<j for j,v in enumerate(W) if D(w,v)==1) for w in W]
P=[sum(1<<j for j,w in enumerate(W) if (w[0]+a*w[1]+b*w[2])%3==c) for a,b,c in product((1,2),(1,2),range(3))]
def bits(m):
 while m:
  z=m&-m;m^=z;yield z.bit_length()-1
H=Counter();S4=set();bad3=[];bad4=[]
def go(R,S,N):
 k=S.bit_count();u=27-(S|N).bit_count();H[k,u]+=1
 if k==3 and u<8:bad3.append(S)
 if k==4:
  if u<7:bad4.append(S)
  else:S4.add(S)
 while R:
  b=R&-R;R^=b;i=b.bit_length()-1;q=S|b
  if any((q&m).bit_count()>4 for m in P):continue
  go(R&A[i],q,N|B[i])
go((1<<27)-1,0,0)
assert max(k for k,u in H)==6
assert all(54+5*k+4*u<100 for k,u in H if k>=5)
print('heavy>=5 all excluded by capacity bound',[(k,u,n) for (k,u),n in sorted(H.items()) if k>=5])
print('bad3',len(bad3),'bad4',len(bad4),'good4',len(S4))
# coordinate and symbol permutation group generated explicitly.
G=[]
for j in range(2):
 p=list(range(3));p[j],p[j+1]=p[j+1],p[j]
 G.append([I[tuple(w[i] for i in p)] for w in W])
for j in range(3):
 for a,b in ((0,1),(1,2)):
  p=[0,1,2];p[a],p[b]=p[b],p[a]
  G.append([I[tuple(p[x] if i==j else x for i,x in enumerate(w))] for w in W])
def orbit(S):
 O={S};queue=[S]
 for m in queue:
  for g in G:
   q=sum(1<<g[i] for i in bits(m))
   if q not in O:O.add(q);queue.append(q)
 return O
reps=[]
while S4:
 s=min(S4);o=orbit(s);assert o<=S4;S4-=o;reps.append((s,len(o)))
print('good4 orbits',len(reps),'sizes',[n for s,n in reps])
def comp(n,k):
 if k==0:
  if n==0:yield ()
  return
 for i in range(min(n,6)+1):
  for T in comp(n-i,k-1):yield (i,)+T
for s,size in reps:
 hv=list(bits(s));U=[i for i in range(27) if not s>>i&1 and not any(B[j]>>i&1 for j in hv)]
 O=[i for i in range(27) if not s>>i&1 and i not in U]
 J=[[j for j,x in enumerate(hv) if B[x]>>i&1] for i in O]
 total=0;surv=0;ex=None
 for e in product(range(3),repeat=4):
  covered=sum(2-max(e[j] for j in t) for t in J)
  slack=28+sum(e)+covered+6*len(U)-100
  for d in range(max(0,slack+1)):
   for df in comp(d,len(U)):
    total+=1;Z=[u for u,z in zip(U,df) if z==0]
    if any(sum(B[i]>>j&1 for j in Z)>2 for i in Z):continue
    surv+=1;ex=(e,df,slack)
 print('orbit',size,'U',len(U),'assignments',total,'surviving',surv,'example',ex,'heavy',[W[i] for i in hv])
