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
 src=sorted(k for k in keys if sum(x if x<=2 else x-5 for x in k)==-1)
 fs={};edges=[];rev=collections.Counter()
 for k in src:
  d=chkkey(k);assert d is not None
  opts=[]
  for z in range(1,5):
   e=canon(((d[0]-z)%5,(d[1]+z)%5)+d[2:])
   if free(e):
    if e not in fs:fs[e]=len(fs)
    opts.append(fs[e]);rev[fs[e]]+=1
  edges.append(tuple(set(opts)))
 # exact augmenting paths; low degree first, reuse visited.
 owner=[-1]*len(fs);match=[-1]*len(src)
 def aug(i,seen):
  for j in edges[i]:
   if j in seen:continue
   seen.add(j)
   if owner[j]<0 or aug(owner[j],seen):
    owner[j]=i;match[i]=j;return True
  return False
 for i in sorted(range(len(src)),key=lambda i:len(edges[i])):
  aug(i,set())
 missing=[src[i]for i,j in enumerate(match)if j<0]
 nz=collections.Counter(sum(x!=0 for x in d)for d in missing)
 print(n,'sources',len(src),'free helpers',len(fs),'matched',len(src)-len(missing),'unmatched',len(missing),'zero degree',sum(not e for e in edges),'helper degrees',collections.Counter(rev.values()),'unmatched nonzero distribution',nz,'sec',round(time.monotonic()-st,2),flush=True)
 if n<=10:
  print('unmatched first', [''.join(map(str,d))for d in missing[:20]],flush=True)
for n in map(int,sys.argv[1:]):go(n)
