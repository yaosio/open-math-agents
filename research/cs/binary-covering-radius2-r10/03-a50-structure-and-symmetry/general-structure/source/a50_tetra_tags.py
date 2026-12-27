import sys,itertools
def setup(row):
 t,*labels=map(int,row.split()); D=set(labels[:t]); S=set(labels[t:]); O=D|S; ids={x:i for i,x in enumerate(labels)}; assert len(labels)==len(O)
 pairs={q:[(ids[a],ids[a^q],int(a in D or (a^q) in D)) for a in O if a^q in O and a<a^q] for q in range(1,128)}
 eq=[]
 for q,p in pairs.items():
  if q in D:continue
  u=sum(w for a,b,w in p); v=len(p)-u
  ix=[]
  if q in S and len(p)==4:ix=p
  if q not in O and 2*u+v==8:
   if v==0:ix=p
   else:ix=[(a,b,w) for a,b,w in p if not w]
  if ix:
   z=0
   for a,b,w in ix:z^=(1<<a)^(1<<b)
   if z:eq.append(z)
 # gauge global translation of non-root tags = not generally symmetry (root fixed); linear quotient offsets are symmetry.
 basis={}
 for a in labels:
  z=a
  for p,k in sorted(basis.items(),reverse=True):
   if z>>p&1:z^=k
  if z:basis[z.bit_length()-1]=z;eq.append(1<<ids[a])
 piv={}
 for z in eq:
  while z:
   j=z.bit_length()-1
   if j in piv:z^=piv[j]
   else:piv[j]=z;break
 free=[j for j in range(len(labels)) if j not in piv]
 vs=[]
 for j in free:
  z=1<<j
  for p,g in sorted(piv.items()):
   if (z&g).bit_count()%2:z^=1<<p
  vs.append(z)
 return D,S,ids,pairs,vs
def passbit(z,D,S,pairs):
 for q,p in pairs.items():
  if q in D:continue
  h=[0,0]
  for a,b,w in p:h[((z>>a)^(z>>b))&1]+=1 if q in S else 1+w
  if min(h)<(2 if q in S else 4):return False
 return True
def main():
 for row in sys.stdin:
  D,S,ids,pairs,vs=setup(row);print('t',len(D),'tag nullity',len(vs),flush=True)
  if len(vs)>26:continue
  good=[];z=0
  for k in range(1<<len(vs)):
   if k:z^=vs[(k&-k).bit_length()-1]
   if passbit(z,D,S,pairs):good.append(z)
  print('valid first bits',len(good),flush=True)
  for x,y in itertools.combinations(good,2):
   if x^y not in good:continue
   ok=True
   for q,p in pairs.items():
    if q in D:continue
    h=[0]*4
    for a,b,w in p:h[(((x>>a)^(x>>b))&1)+2*(((y>>a)^(y>>b))&1)]+=1 if q in S else 1+w
    if min(h)<(1 if q in S else 2):ok=False;break
   if ok:print('K-TAGS',x,y,flush=True)
if __name__=='__main__':main()
