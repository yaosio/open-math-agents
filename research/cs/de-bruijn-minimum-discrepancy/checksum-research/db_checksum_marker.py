import itertools,sys,collections,time
def canon(d):return min(d[i:]+d[:i]for i in range(len(d)))
def key(w):
 return canon(((w[-1]-w[0]-1)%5,)+tuple((a-b)%5 for a,b in zip(w,w[1:])))
def rep(d):
 w=[0]
 for a in d[1:]:w.append((w[-1]-a)%5)
 return tuple(w)
def free(d):
 w=rep(d)
 for i in range(len(w)):
  v=set(w[i:]+tuple((x+1)%5 for x in w[:i]))
  if any(a not in v and (a+1)%5 not in v for a in range(5)):return False
 return True
def checksum(d):return sum(i*(x if x<=2 else x-5)for i,x in enumerate(d))%len(d)
def chkkey(d):
 a=[d[i:]+d[:i]for i in range(len(d)) if checksum(d[i:]+d[:i])==0]
 return a[0] if len(a)==1 else None
def go(n):
 st=time.monotonic();keys={key(w)for w in itertools.product(range(3),repeat=n)}
 total=0;hits=[];nv=collections.Counter();types=collections.Counter();sumhits=collections.Counter();inv={}
 for k in keys:
  if sum(x if x<=2 else x-5 for x in k)!=-1:continue
  d=chkkey(k);assert d is not None
  total+=1;opts=[]
  for z in range(1,5):
   e=((d[0]-z)%5,(d[1]+z)%5)+d[2:]
   e=canon(e)
   if free(e):
    opts.append(z)
    sumhits[sum(x if x<=2 else x-5 for x in e)]+=1
    inv.setdefault(z,collections.Counter())[e]+=1
  if opts:hits.append(k);nv[len(opts)]+=1
  else:types[d[:2]]+=1
 print(n,'total',total,'fixed-index hits',len(hits),'optcounts',nv,'miss types',types,'sumhits',sumhits,
       'fixed voltage collisions',{z:sum(c-1 for c in a.values())for z,a in inv.items()},'sec',round(time.monotonic()-st,2),flush=True)
for n in map(int,sys.argv[1:]):go(n)
