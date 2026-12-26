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
 keys={key(w)for w in itertools.product(range(3),repeat=n)}
 hist=collections.Counter();bad=[]
 for k in keys:
  if sum(x if x<=2 else x-5 for x in k)!=-1:continue
  for i in range(n):
   d=k[i:]+k[:i]
   if not any(free(((d[0]-z)%5,(d[1]+z)%5)+d[2:])for z in range(1,5)):
    hist[sum(x!=0 for x in k)]+=1
    if sum(x!=0 for x in k)>7:bad.append((k,i))
    break
 print(n,hist,'dense bad',len(bad),'example',bad[:2],flush=True)
for n in map(int,sys.argv[1:]):go(n)
