import sys,math
from a50_tetra_tags import setup
def solve(eq,n):
 piv={}
 for z,b in eq:
  while z:
   j=z.bit_length()-1
   if j in piv:g,c=piv[j];z^=g;b^=c
   else:piv[j]=(z,b);break
  if not z and b:return None
 def finish(z,inhom):
  for j,(g,b) in sorted(piv.items()):
   if ((z&g).bit_count()%2)^(b if inhom else 0):z^=1<<j
  return z
 return finish(0,True),[finish(1<<j,False) for j in range(n) if j not in piv]
def run(row):
 row,hs=row.split('|');D,S,ids,pairs,_=setup(row)
 n=len(ids);x=sum(int(h)<<j for j,h in enumerate(hs.split()))
 eq=[];jobs=[]
 # gauge second bit offsets by linear quotient.
 basis={}
 for a,i in ids.items():
  z=a
  for p,k in sorted(basis.items(),reverse=True):
   if z>>p&1:z^=k
  if z:basis[z.bit_length()-1]=z;eq.append((1<<i,0))
 for q,p in pairs.items():
  if q in D:continue
  pp=[[],[]]
  for a,b,w in p:pp[((x>>a)^(x>>b))&1].append(((1<<a)^(1<<b),1 if q in S else 1+w))
  for group in pp:
   need=1 if q in S else 2
   if sum(w for z,w in group)<2*need:return None
   jobs.append((group,need))
   if need==1 and len(group)==2:eq.append((group[0][0]^group[1][0],1))
   if need==2:
    ds=[z for z,w in group if w==2];ss=[z for z,w in group if w==1]
    if len(ds)==2 and len(ss)<=1:eq.append((ds[0]^ds[1],1))
    if len(ds)==1 and len(ss)==2:
     for z in ss:eq.append((ds[0]^z,1))
    if not ds and len(ss)==4:eq.append((ss[0]^ss[1]^ss[2]^ss[3],0))
 result=solve(eq,n)
 if result is None:return (-1,0)
 y,vs=result;good=0
 if len(vs)>25:return (len(vs),-1)
 for k in range(1<<len(vs)):
  if k:y^=vs[(k&-k).bit_length()-1]
  for group,need in jobs:
   c=[0,0]
   for z,w in group:c[(z&y).bit_count()%2]+=w
   if min(c)<need:break
  else:
   good+=1;print('K-TAGS',row.strip(),'|',x,y,flush=True)
 return len(vs),good
for row in sys.stdin:
 print('RESULT',run(row),flush=True)
