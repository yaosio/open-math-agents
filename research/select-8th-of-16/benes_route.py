"""Route arbitrary power-of-two permutations through a fixed Benes
network. Each stage is represented by (stride, low-endpoint mask).
Returned route is checked by explicit evaluation, not trusted."""
import random,time
def apply_stage(i,d,M):
 if M>>i&1:return i+d
 if i>=d and M>>(i-d)&1:return i-d
 return i
def route(f):
 n=len(f);assert n and n&(n-1)==0 and sorted(f)==list(range(n))
 if n==1:return []
 if n==2:return [(1,int(f[0]==1))]
 h=n//2
 # 2-colour the edges between each input-pair and output-pair.
 inv=[f.index(j) for j in range(n)]
 color=[None]*n
 for i in range(n):
  if color[i]is not None:continue
  color[i]=0;work=[i]
  while work:
   x=work.pop()
   for y in [x^h, inv[f[x]^h]]:
    c=1-color[x]
    if color[y] is None:color[y]=c;work.append(y)
    else:assert color[y]==c
 front=sum(1<<i for i in range(h) if color[i]==1)
 back=sum(1<<j for j in range(h) if color[inv[j]]==1)
 subs=[]
 for c in (0,1):
  p=[None]*h
  for i in range(n):
   if color[i]==c:p[i%h]=f[i]%h
  assert sorted(p)==list(range(h));subs.append(route(p))
 assert [x[0]for x in subs[0]]==[x[0]for x in subs[1]]
 return [(h,front)]+[(d,a|(b<<h))for (d,a),(_,b)in zip(*subs)]+[(h,back)]
def verify(f,st):
 n=len(f)
 out=list(range(n))
 for d,M in st:
  assert d>0 and not (M&(M<<d)) and (M<<d)<1<<n
  out=[apply_stage(i,d,M)for i in out]
 assert out==f,(f,out,st)
if __name__=='__main__':
 rng=random.Random(16);t=time.monotonic()
 for n in (2,4,8,16,32,64):
  for _ in range(2000):
   f=list(range(n));rng.shuffle(f);st=route(f);verify(f,st)
  print(n,len(st),'fixed stages, 2000 exact random permutations checked',flush=True)
 print('seconds',time.monotonic()-t)
