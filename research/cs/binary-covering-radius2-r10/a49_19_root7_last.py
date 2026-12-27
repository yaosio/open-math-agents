"""Exact common-spectrum join for the single marked root7 orbit."""
import itertools,collections,json,re
R=json.load(open('a49-19-root8-orbits.json'))
L=open('a49-19-root8-spectrum.log').read();P={};rows=[]
for line in L.splitlines():
 if line.startswith('KEEP '):rows.append(tuple(map(int,line[5:].strip(',').split(','))))
 if line.startswith('PROFILE '):
  s=line.split();assert len(rows)==int(s[10])
  if rows:P[int(s[1]),int(s[3])]=rows
  rows=[]
a,cent=json.load(open('a49-19-root7-marked-orbits.json'))[0]
G=[]
for u in range(1,16):
 for v in set(range(16))-{0,u}:
  S={0,u,v,u^v}
  for w in set(range(16))-S:
   U=S|{x^w for x in S}
   for z in set(range(16))-U:
    G.append(tuple((u if x&1 else 0)^(v if x&2 else 0)^(w if x&4 else 0)^(z if x&8 else 0)for x in range(16)))
D=[]
for v in a:
 p=(v&-v).bit_length()-1
 def proj(x):
  y=x^(v if x>>p&1 else 0);return (y&((1<<p)-1))|((y>>(p+1))<<p)
 b=list(map(proj,a));b.remove(0);c=proj(cent);C=collections.Counter(b)
 m=None
 for (i,gamma),N in P.items():
  # Fast weight signature not necessary here.
  for g in G:
   if g[gamma]==c and collections.Counter(g[x]for x in R[i])==C:
    m=(i,gamma,g,N);break
  if m:break
 assert m
 i,gamma,g,N=m
 U=[u for u in range(32)if (u&v).bit_count()%2==0]
 rows=[]
 for n in N:
  Z=[0]*16
  for j,x in enumerate(n):Z[g[j]]=x
  V=[]
  for u in U:
   # u·x equals u'·proj(x) when u annihilates v.
   w=(u&((1<<p)-1))|((u>>(p+1))<<p)
   V.append(sum(x*(-1)**((j&w).bit_count()%2)for j,x in enumerate(Z)))
  rows.append(dict(zip(U,V)))
 D.append((v,U,rows))
 print('quotient',v,'profile',i,gamma,'rows',len(rows),flush=True)
D.sort(key=lambda x:len(x[2]))
Q=[{0:30}]
for v,U,rows in D:
 new={}
 for z in Q:
  for r in rows:
   if any(z[u]!=x for u,x in r.items()if u in z):continue
   x=z|r;new[tuple(sorted(x.items()))]=x
 Q=list(new.values());print('join',v,'partial spectra',len(Q),flush=True)
 if not Q:break
if Q:
 B=collections.Counter(a);B[0]+=7;valid=0
 for z in Q:
  U=[u for u in range(32)if u not in z]
  domains=[]
  for u in U:
   lim=11-abs(sum(n*(-1)**((u&v).bit_count()%2)for v,n in B.items()))
   domains.append([y for y in range(-10,11,2)if abs(y)<=lim and (y-(30-2*((u&cent).bit_count()%2)))%4==0])
  for Y in itertools.product(*domains):
   X=z|dict(zip(U,Y));N=[sum(X[u]*(-1)**((u&v).bit_count()%2)for u in range(32))for v in range(32)]
   if any(n<0 or n%32 for n in N):continue
   T=[n//32 for n in N]
   if all(sum(n*T[i^v]for v,n in B.items())>=16 for i in range(32)):valid+=1;print('KEEP',T)
 print('valid',valid)
else:print('valid 0')
