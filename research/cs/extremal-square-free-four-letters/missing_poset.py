from collections import deque,Counter
from itertools import permutations
A=range(4)
edges=list(permutations(A,2));ix={e:i for i,e in enumerate(edges)}
def e(mask,a,b):return a!=b and bool(mask>>ix[a,b]&1)
def possible(mask):
 inc=[a for a in A if all(a==b or e(mask,b,a) for b in A)]
 out=[a for a in A if all(a==b or e(mask,a,b) for b in A)]
 if len(inc)<2 or len(out)<2:return False
 for first,second in permutations(inc,2):
  start=(second,1<<ix[first,second],first in out and second in out)
  Q=deque([start]);seen={start}
  while Q:
   a,s,last=Q.popleft()
   if s==mask and last:return True
   for b in A:
    if e(mask,a,b):
     new=(b,s|1<<ix[a,b],a in out and b in out)
     if new not in seen:seen.add(new);Q.append(new)
 return False
def canon(mask):
 return min(sum(1<<ix[p[a],p[b]] for a,b in edges if e(mask,a,b)) for p in permutations(A))
c=Counter();d=Counter();cl=set();examples={}
n0=n1=0
for mask in range(1<<12):
 if not all(e(mask,a,c) or e(mask,c,b) or not e(mask,a,b) for a,b,c in permutations(A,3)):continue
 n0+=1
 if any(not e(mask,a,b) and not e(mask,b,a) for a,b in edges):continue
 if sum(all(e(mask,b,a) for b in A if a!=b)for a in A)<2 or sum(all(e(mask,a,b)for b in A if a!=b)for a in A)<2:continue
 n1+=1;c[mask.bit_count()]+=1
 if not possible(mask):continue
 k=mask.bit_count();d[k]+=1;cl.add(canon(mask));examples.setdefault(k,[(a,b)for a,b in edges if not e(mask,a,b)])
print('preorder masks',n0,'endpoint filters',n1,c,'walk-realizable',sum(d.values()),d,'isomorphism classes',len(cl))
print('examples missing edges',examples)
print('classes', [(m.bit_count(),[(a,b)for a,b in edges if not e(m,a,b)])for m in sorted(cl)])
