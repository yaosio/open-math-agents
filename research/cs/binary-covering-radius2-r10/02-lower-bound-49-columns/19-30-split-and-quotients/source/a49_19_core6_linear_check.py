"""Necessary XOR relations from exact 16-point cells, for any six-circuit quotient."""
import collections
def check(S,N,cent,sidon=False):
 B=collections.Counter(S);B[0]+=6
 # Unknown XORs of small-side exterior fibres and large-side occupied fibres.
 names=[('s',x)for x in B if x]+[('l',y)for y,n in enumerate(N)if n]
 idx={x:i for i,x in enumerate(names)}
 def bit(k):return 1<<idx[k]
 R={};rows=0
 for g in range(32):
  if sum(n*N[g^x]for x,n in B.items())!=16:continue
  z=0;rows+=1
  for x,m in B.items():
   if x==0:continue # core of six XOR zero, even cardinality
   y=g^x;n=N[y]
   if n&1:z^=bit(('s',x))
   if n and m&1:z^=bit(('l',y))
  while z:
   k=z.bit_length()-1
   if k in R:z^=R[k]
   else:R[k]=z;break
 def red(z):
  y=0
  while z:
   k=z.bit_length()-1
   if k in R:z^=R[k]
   else:z^=1<<k;y^=1<<k
  return y
 F={x:red(bit(x))for x in names}
 if cent==0:
  z=0
  for y,n in enumerate(N):
   if n:z^=F['l',y]
  if z==0:return False,'centroid'
 for x,m in B.items():
  if x and m==2 and F['s',x]==0:return False,'double'
 singles=[x for x,m in B.items()if x and m==1]
 # Include origin of actual six-circuit at0, whose internal coordinate is fixed zero.
 G={x:F['s',x]for x in singles};G[0]=0
 P=collections.defaultdict(list)
 for i,x in enumerate(G):
  for y in list(G)[:i]:
   P[x^y,G[x]^G[y]].append((x,y))
 planes=set()
 for k,V in P.items():
  if len(V)>2:return False,'three pairs'
  if len(V)==2:planes.add(tuple(sorted(V[0]+V[1])))
 if sidon and planes:return False,'forced plane'
 used=set()
 for p in planes:
  if used.intersection(p):return False,'intersecting planes'
  used.update(p)
 if len(planes)+sum(m==2 for m in B.values())>4:return False,'too many planes'
 return True,('rank',len(R),'rows',rows,'forced planes',len(planes))
