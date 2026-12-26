"""Retain only extremal letter occurrences and short ordered gap samples.
Preserves every reachable endpoint signature under <=d substitutions.
"""
from itertools import product,combinations
from random import Random
from collections import deque

def compress(w,d,k=None):
 if not w:return (),()
 if k is None:k=max(w)+1
 first=[[]for _ in range(k)];last=[deque(maxlen=d+1)for _ in range(k)]
 for i,x in enumerate(w):
  if len(first[x])<d+1:first[x].append(i)
  last[x].append(i)
 marks=sorted({i for p in first for i in p}|{i for p in last for i in p})
 take=[]
 for a,b in zip(marks,marks[1:]):take.append(a);take.extend(range(a+1,min(b,a+1+d)))
 take.append(marks[-1]);return tuple(w[i]for i in take),tuple(take)
def endpoint(w,k):
 F={};L={}
 for i,a in enumerate(w):F.setdefault(a,i);L[a]=i
 # endpoints in positional order, with tags for simultaneous first/last.
 return tuple(tuple((a,b)for b,M in enumerate((F,L))for a in sorted(M)if M[a]==i) for i in sorted(set(F.values())|set(L.values())))
def free(w,k):
 F={};L={}
 for i,a in enumerate(w):F.setdefault(a,i);L[a]=i
 return all(a in F or ((a-1)%k in F and (a+1)%k in L and F[(a-1)%k]<L[(a+1)%k])for a in range(k))
def reachable(w,d,k,signature=endpoint):
 S={signature(w,k)};n=len(w)
 for j in range(1,d+1):
  for I in combinations(range(n),j):
   for v in product(*(tuple(a for a in range(k)if a!=w[i])for i in I)):
    W=list(w)
    for i,x in zip(I,v):W[i]=x
    S.add(signature(W,k))
 return S
if __name__=='__main__':
 r=Random(19);checks=0
 for k in (2,3,4,6):
  for d in (0,1,2):
   for j in range(20):
    # skewed/block words deliberately create large gaps between marked extrema.
    w=tuple(r.randrange(k) for _ in range(8+j%9)) if j%2 else tuple(x for x in range(k)for _ in range(3+j%5))
    c,ix=compress(w,d,k);assert len(c)<=2*k*(d+1)**2-d
    assert reachable(w,d,k)==reachable(c,d,k),(k,d,w,c)
    checks+=1
 print(checks,'exact endpoint-signature reachable-set comparisons PASS')
