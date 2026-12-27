import itertools,collections,time
from collections import Counter
G=[1,2,4,8,16,31];P=251
def patterns(a,off,l,good):
 # Signs (-1)^bit. Equation sum_i s_i x(y+g_i) = 4*x(y)
 sg=[(-1)**((l&(a^(off if i==5 else 0))).bit_count()%2)for i in range(6)]
 R=[]
 for y in good:
  r=[0]*32;r[y]=-4
  for i,g in enumerate(G):r[y^g]+=sg[i]
  R.append([x%P for x in r])
 piv=[];j=0
 for i in range(32):
  h=next((h for h in range(j,len(R))if R[h][i]),None)
  if h is None:continue
  R[j],R[h]=R[h],R[j];v=pow(R[j][i],-1,P);R[j]=[x*v%P for x in R[j]]
  for h in range(len(R)):
   if h!=j and R[h][i]:v=R[h][i];R[h]=[(x-v*y)%P for x,y in zip(R[h],R[j])]
  piv.append(i);j+=1
 free=[i for i in range(32)if i not in piv]
 out=[]
 for b in range(1<<len(free)):
  # global inversion symmetry: fix first free sign +1
  if b&1:continue
  v=[0]*32
  for i,k in enumerate(free):v[k]=P-1 if b>>i&1 else 1
  for i,k in enumerate(piv):
   x=-sum(R[i][j]*v[j] for j in free)%P
   if x not in (1,P-1):break
   v[k]=x
  else:
   s=sum(1<<i for i,x in enumerate(v)if x==P-1)
   # independently check each vertex exactly one relative edge sign differs.
   masks={}
   for y in good:
    m=0
    for i,g in enumerate(G):
     if ((s>>y)^(s>>(y^g))^(sg[i]<0))&1:m|=1<<i
    if m.bit_count()!=1:raise RuntimeError('bad mod solve')
    masks[y]=m
   out.append((s,masks))
 return out,len(free)
def check(T,off,sep):
 S=set(range(16))-set(T)
 plane=next(set(X)for X in itertools.combinations(S,4)if X[0]^X[1]^X[2]^X[3]==0)
 a=min(plane);H={x^a for x in plane};b,c=sorted(S-plane)
 L=[x for x in range(1,16)if all((x&y).bit_count()%2==0 for y in H)]
 l1=next(x for x in L if (x&(b^a)).bit_count()%2==1 and (x&(c^a)).bit_count()%2==0)
 l2=next(x for x in L if (x&(b^a)).bit_count()%2==0 and (x&(c^a)).bit_count()%2==1)
 e=[0,(1<<sep)-1];good=set(range(32))-{x^y for x in e for y in [0,*G]}
 A,f1=patterns(a,off,l1,good);B,f2=patterns(a,off,l2,good)
 Ds=sorted(set(range(32))-{0,*G,*[a^b for a,b in itertools.combinations(G,2)]})
 n=0;cap=0;surv=0
 for u,um in A:
  for v,vm in B:
   if any(um[y]&vm[y]for y in good):continue
   n+=1;p=[(u>>y&1)|((v>>y&1)<<1)for y in range(32)];row=[]
   for d in Ds:
    c=Counter(p[y]^p[y^d]for y in range(32)if y<(y^d));row.append(c)
    if sum(max(0,4-c[j])for j in range(4))>2+(e[0]!=e[1]and e[0]^e[1]==d):break
   else:
    cap+=1
    for a,b in itertools.product(range(4),repeat=2):
     if all(all(c[j]+(a^p[e[0]^d]==j)+(b^p[e[1]^d]==j)+(e[0]!=e[1]and e[0]^e[1]==d and a^b==j)>=4 for j in range(4))for d,c in zip(Ds,row)):
      surv+=1
 return len(A),len(B),f1,f2,n,cap,surv
t=time.time()
for l in open('a50-rank9-repeat-shapes.in'):
 i,q,off,*T=map(int,l.split())
 if q==6 and i in (98,100,102,103,104):
  print(i,off,[check(T,off,d)for d in range(4)],'sec',round(time.time()-t,3),flush=True)
