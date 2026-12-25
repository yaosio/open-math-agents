"""Exact meet-in-the-middle between full forward states and partial regressed
requirements; expand smaller estimated frontier, compare matching intersections.
A meeting of total depth d after layers a,b with d<=a+b certifies optimality:
every shorter solution has a split within the two completed depths.
"""
import random,time,collections
from regression_search import forward,regress
from rank_sat import BASE
def bidi(n,A,mask,bits):
 N=1<<n;fr=[0];FD={0:0};br=[(mask,bits)];BD={(mask,bits):0};af=ab=0;fc=bc=0
 byeffect=[[]for _ in range(2*n)]
 for p,e in A:
  if p!=e:byeffect[e].append(p)
 bymask={mask:{bits:0}}
 def match_req(r):
  m,b=r;free=(N-1)^m;best=None
  if 1<<free.bit_count() <= len(FD):
   z=free
   while True:
    x=FD.get(b|z)
    if x is not None:best=x if best is None else min(best,x)
    if z==0:break
    z=(z-1)&free
  else:
   for s,d in FD.items():
    if s&m==b:best=d if best is None else min(best,d)
  return best
 def match_state(s):
  best=None
  for m,by in bymask.items():
   x=by.get(s&m)
   if x is not None:best=x if best is None else min(best,x)
  return best
 def dominated(m,b,d):
  # A subset requirement known no later is always at least as easy.
  z=m
  while z:
   z=(z-1)&m
   x=BD.get((z,b&z))
   if x is not None and x<=d:return True
  return False
 initial=match_state(0)
 if initial is not None:return initial,0,0
 while fr and br:
  # A forward state scans all action rules; a regressed state scans
  # rules producing only its required literals. Estimate expansion work.
  cf=len(fr)*max(1,len(A));cb=sum(sum(len(byeffect[2*i+(b>>i&1)])for i in range(n)if m>>i&1)for m,b in br)
  best=None
  if cf<=cb:
   nf=[];af+=1
   for u in fr:
    fc+=1
    for p,e in A:
     if(u>>(p//2)&1)!=p%2:continue
     v=(u&~(1<<(e//2)))|((e%2)<<(e//2))
     if v in FD:continue
     FD[v]=af;nf.append(v);b=match_state(v)
     if b is not None:best=af+b if best is None else min(best,af+b)
   fr=nf
  else:
   nb=[];ab+=1
   for m,b in br:
    bc+=1
    for j in range(n):
     if not(m>>j&1):continue
     e=2*j+(b>>j&1);m0=m^(1<<j);b0=b&m0
     for p in byeffect[e]:
      i=p//2;s=p%2
      if(m0>>i&1)and(b0>>i&1)!=s:continue
      vmask=m0|1<<i;vbits=(b0&~(1<<i))|(s<<i);v=(vmask,vbits)
      if v in BD or dominated(vmask,vbits,ab):continue
      BD[v]=ab;nb.append(v);bymask.setdefault(vmask,{})[vbits]=ab
      f=match_req(v)
      if f is not None:best=ab+f if best is None else min(best,ab+f)
   br=nb
  if best is not None:
   assert best<=af+ab
   return best,fc,bc
 return None,fc,bc
if __name__=='__main__':
 rng=random.Random(39);print('paper',forward(7,BASE,127,105),bidi(7,BASE,127,105),flush=True)
 for n,k,num in[(7,7,200),(10,10,100),(12,2,80),(12,4,80)]:
  U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e];ts=[0.,0.,0.];expanded=[0,0,0]
  for _ in range(num):
   A={a for a in U if rng.random()<rng.uniform(.03,.16)};mask=sum(1<<i for i in rng.sample(range(n),k));bits=rng.randrange(1<<n)&mask
   res=[]
   for i,fun in enumerate((forward,regress,bidi)):
    t=time.perf_counter();v=fun(n,A,mask,bits);ts[i]+=time.perf_counter()-t;res.append(v[0]);expanded[i]+=v[1]+(v[2]if i==2 else 0)
   assert res[0]==res[1]==res[2],(n,A,mask,bits,res)
  print('n',n,'goal bits',k,'tasks',num,'expanded f/r/b',expanded,'seconds',list(map(lambda x:round(x,3),ts)),flush=True)
