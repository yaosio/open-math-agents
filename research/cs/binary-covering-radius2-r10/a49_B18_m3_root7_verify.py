"""Solver-free exact integer checker for saved cut chains."""
import json,glob,sys,gzip,gzip
# Keep the independent verifier pure stdlib; reconstruct the original rows.
from collections import Counter
def initial(k,a):
 n=1<<k;need=512//n;U=8;C=Counter(a)
 A=[];b=[]
 for i in range(n):
  r=[0]*n;r[i]=1;A.append(r);b.append(0 if i==0 else U)
 for i in range(n):
  r=[7*int(i==j)+C[i^j]for j in range(n)]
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
 P=[]
 for f in sorted(glob.glob('a49-B18-m3-root7-bundle-*.json.gz')):
  with gzip.open(f,'rt')as z:P.extend(json.load(z))
 R=json.load(open('a49-B18-m3-root7-orbits.json'))
 assert {p['orbit']for p in P}==set(range(25))and len(P)==25
 print('PASS',len(P),'certificates',sum(verify(5,R[p['orbit']],p)for p in P),'cuts')
