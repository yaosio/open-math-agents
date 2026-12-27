"""Exact independent integer verifier for R256/R272 coset dual certificates.
No LP solver; independently reconstruct every admissible local four-point pattern.
"""
import json,itertools,sys
import numpy as np
from collections import Counter
from math import comb

def rm(w,strict=False):
 if not 0<=w<=512:return False
 w=min(w,512-w)
 if w==0:return True
 if w<64 or w%4:return False
 if w<128:
  x=128-w
  if x&(x-1):return False
  if strict and x<8:return False
 return True

def inv(vals):
 n=len(vals);v=[]
 for p in range(n):
  a=sum(t*(-1)**((p&i).bit_count()%2)for i,t in enumerate(vals))
  assert a%n==0
  v.append(a//n)
 return v

def getEL(R,k):
 n1=R-1-k;n5,rr=divmod(-202+22*n1-74*k+6*(1024-R),32);assert rr==0
 n3=1024-R-n5
 num=202*100+4*sum(n*(2*t*t-24)*t for t,n in [(1,n1),(-3,n3),(5,n5),(-7,k)])
 assert num%1024==0
 return num//1024

def matrix(cert,R,CODES):
 is7=(R==256);strict=is7;k=7 if is7 else 3;m=1 if is7 else 2
 if is7:
  C=CODES[cert['code']]['C'];U1,U2,neg=cert['map'];S=[1<<j for j in range(7)];corr=True;exact=True
 else:
  r=cert['rank'];C=list(range(1<<r));U1,U2,neg=(cert[x]for x in ('U1','U2','neg'));S=[1,2,3]if r==2 else [1,2,4]
  t=([25,-7,-7,-7]if r==2 else [25,-7,-7,cert['others'][0],-7,*cert['others'][1:]])
  L=inv([4*x for x in t]);T=inv([101]+[x*x-12 for x in t[1:]])
  corr=(cert['mode']=='corr');exact=corr
 # choose representatives independently by quotient partition
 im=(0,U1,U2,U1^U2);todo=set(C);reps=[]
 while todo:
  p=min(todo);reps.append(p);todo-={p^x for x in im}
 G=len(reps)+1;cosets=256//len(reps)
 b=[1]+[cosets-int(p==0)for p in reps]
 if is7:b += [-28,37]*7
 else:
  for x,y in zip(L,T):b.extend([x,y])
 b += [50,101,*( [1]*3 if exact else [3]*3 ),1024*R-R*R,getEL(R,k)]
 if corr:b += [0]*9
 assert b==cert['b'],(R,cert.get('map'),b,cert['b'])
 rows=[]
 for j,p in enumerate([0]+reps):
  special=j==0
  for a in itertools.product((0,1),repeat=4):
   ac=sum(a)
   if special and ac-2*a[neg]!=m:continue
   ap=[sum(a[i]*a[i^d]for i in range(4))//2 for d in (1,2,3)]
   for t in itertools.product((0,1),repeat=4):
    if special and t[0]:continue
    pat=[p^h for h in im]
    l=[ac-2*a[u^neg]for u in range(4)]
    v=[sum((-1)**((s&x).bit_count()%2)for s in S)for x in pat]
    h=[32*l[u]+4*(1+v[u])-64*t[u]for u in range(4)]
    if special:h[0]=R
    indices=range(1,4)if special else range(4)
    if any(abs(h[u])>R or (R+h[u])%2 or not rm((R+h[u])//2,strict) or not rm((R-h[u])//2,strict)for u in indices):continue
    col=[int(j==i)for i in range(G)]
    if is7:
     for s in S:
      col.extend([sum(l[u]*(-1)**((s&pat[u]).bit_count()%2)for u in range(4)),sum(t[u]*(-1)**((s&pat[u]).bit_count()%2)for u in range(4))])
    else:
     for x in C:col.extend([sum(l[u]for u in range(4)if pat[u]==x),sum(t[u]for u in range(4)if pat[u]==x)])
    col += [ac,sum(t),*[ap[d-1]-2*t[d]*int(exact and special)for d in (1,2,3)],sum(h[u]**2 for u in indices),sum(2*t[u]*l[u]for u in indices)]
    if corr:
     for d in (1,2,3):
      col.extend([sum(h[u]*h[u^d]for u in range(4))-int(special)*1024*h[d],
                  sum(h[u]*l[u^d]for u in range(4))-int(special)*(4*h[d]-32*v[d]+96),
                  sum(2*h[u]*t[u^d]for u in range(4))-int(special)*(-22*h[d]+96*v[d]+224)])
    rows.append(col)
 if not exact:
  for j in range(3):
   a=[0]*len(b);a[-5+j]=1;rows.append(a)
 assert rows
 return b,rows

def check(d,R,CODES):
 # exact integer check. Use machine ints only after a strict no-overflow bound.
 b,rows=matrix(d,R,CODES);y=d['y'];assert len(y)==len(b)
 rhs=sum(a*x for a,x in zip(y,b));assert rhs==d['rhs']<0
 bound=max(abs(x)for x in y)*max(abs(x)for row in rows for x in row)*len(b)
 if bound<2**62:
  v=np.asarray(rows,dtype=np.int64)@np.asarray(y,dtype=np.int64);assert int(v.min())>=0
 else:assert all(sum(a*x for a,x in zip(row,y))>=0 for row in rows)
if __name__=='__main__':
 R=int(sys.argv[1]);CODES=json.load(open('astra-S7-even-codes.json'))
 data=json.load(open(f'astra-R{R}-compact-dual.json'));seen=set()
 for d in data:
  k=(d['code'],tuple(d['map']))if R==256 else(d['rank'],tuple(d['others']),d['U1'],d['U2'],d['neg'])
  if k in seen:continue
  check(d,R,CODES);seen.add(k)
  if len(seen)%100==0:print('checked',len(seen),flush=True)
 if R==256:
  M=json.load(open('astra-S7-map-orbits.json'));assert seen=={(i,tuple(m))for i,L in enumerate(M)for m in L} and len(seen)==123
 else:
  reps=[tuple(map(int,l.split()))for l in open('astra-rank2-R272-r3-reps.txt')]
  expected={(2,(),a,b,h)for a,b in itertools.product(range(4),repeat=2)for h in range(4)}
  expected|={(3,r,a,b,h)for r in reps for a,b in itertools.product(range(8),repeat=2)for h in range(4)}
  assert seen==expected and len(seen)==2880
 print('PASS all',len(seen),'R',R,'coset certificates',flush=True)
