"""Solver-free exact integer checker for saved cut chains."""
import json,glob,sys,gzip
# Keep the independent verifier pure stdlib; reconstruct the original rows.
from collections import Counter
def initial(k,a):
 n=1<<k;need=512//n;U=7 if k==5 else 5;C=Counter(a)
 A=[];b=[]
 for i in range(n):
  r=[0]*n;r[i]=1;A.append(r);b.append(0 if i==0 else U)
 for i in range(n):
  r=[8*int(i==j)+C[i^j]for j in range(n)]
  A.extend([[-x for x in r],r]);b.extend([-need,need+46])
 for u in range(1,n):
  w=sum((v&u).bit_count()%2 for v in a);lim=13-abs(18-2*w)
  r=[(u&j).bit_count()%2 for j in range(n)];A.extend([r,[-x for x in r]]);b.extend([(31+lim)//2,-((31-lim+1)//2)])
 return A,b,[[1]*n],[31]
def verify(k,a,proof):
 A,b,F,f=initial(k,a);n=1<<k;checks=0
 for c,cert in proof['cuts']:
  upper,M,y,z=cert
  assert isinstance(M,int)and M>0 and all(isinstance(x,int)and x>=0 for x in y)and all(isinstance(x,int)for x in z)
  assert len(y)==len(A)and len(z)==len(F)and len(c)==n
  # sparse arithmetic: ignore zero multipliers
  terms=[(x,r)for x,r in zip(y,A)if x]+[(x,r)for x,r in zip(z,F)if x]
  assert all(sum(x*r[i]for x,r in terms)>=M*c[i]for i in range(n))
  assert (sum(x*r for x,r in zip(y,b))+sum(x*r for x,r in zip(z,f)))//M==upper
  A.append(c);b.append(upper);checks+=1
 y,z=proof['final'];assert len(y)==len(A)and len(z)==len(F)and all(isinstance(x,int)and x>=0 for x in y)and all(isinstance(x,int)for x in z)
 terms=[(x,r)for x,r in zip(y,A)if x]+[(x,r)for x,r in zip(z,F)if x]
 assert all(sum(x*r[i]for x,r in terms)>=0 for i in range(n))
 assert sum(x*r for x,r in zip(y,b))+sum(x*r for x,r in zip(z,f))<0
 return checks
if __name__=='__main__':
 total=0;P=[]
 bundles=sorted(glob.glob('a49-B18-m4-cut-bundle-*.json.gz'))
 if bundles:
  for f in bundles:
   with gzip.open(f,'rt')as z:P.extend(json.load(z))
 else:
  for f in sorted(glob.glob('a49-B18-m4-k*-orbit*-cut-certified.json')):P.append(json.load(open(f)))
 assert len(P)==50 and {p['orbit']for p in P if p['k']==5}==set(range(46))and {p['orbit']for p in P if p['k']==6}==set(range(4))
 for p in P:
  k=p['k'];i=p['orbit'];a=json.load(open(f'a49-B18-m4-k{k}-dual-orbits.json'))[i]
  total+=verify(k,a,p)
 print('PASS',len(P),'certificates',total,'cuts')
