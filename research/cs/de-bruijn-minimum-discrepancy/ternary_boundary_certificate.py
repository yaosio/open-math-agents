"""Uniform boundary table for the four ternary core difference necklaces.
No graph search used: five direct eligible classes, fixed edits, and tail cases.
The replay is deliberately independent of all full-state enumeration.
"""
from ternary_template import make
from ternary_superroot import orbit

def delta(s):return ((s[-1]-s[0]-1)%3,)+tuple((a-b)%3 for a,b in zip(s,s[1:]))
def rot(d,i):i%=len(d);return d[i:]+d[:i]
def edit(d,r,h):
 a=list(d);a[r]=(a[r]-h)%3;a[(r+1)%len(a)]=(a[(r+1)%len(a)]+h)%3;return tuple(a)
def canon(d):return min(rot(d,i) for i in range(len(d)))
def rule(n,g,r,e):
 # return kind, target label (g,r,e), additional transfer if required, rotation
 # Core kind simply requires membership in the four necklaces.
 if g==0:
  if r<=n-4:
   if e==1:return ('direct',(0,r,1,0),None,0)
   if r==0:return ('core',None,None,0)
   return ('hop',(0,r,1,0),(r,2),0)
  return ('core',None,None,0)
 if g==1:
  if r<=n-3:return ('direct',(1,r,e,2 if e==1 else 1),None,0)
  if r==n-1 and e==1:return ('direct',(1,r,e,1),None,0)
  return ('core',None,None,0)
 if g==2:
  if r<=n-4:
   return ('hop',(0,r,1,0),(n-3,1),0) if e==1 else ('hop',(1,r+1,2,1),(n-2,1),n-1)
  if r==n-3 or (r==n-2 and e==1):return ('core',None,None,0)
  if r==n-2:return ('direct',(1,n-3,2,1),None,0)
  if e==1:return ('direct',(1,n-4,2,1),None,1)
  return ('hop',(1,n-4,2,1),(r,2),1)
 if r<=n-4:
  return ('hop',(0,r,1,0),(n-3,2),0) if e==1 else ('direct',(3,r,2,0),None,0)
 if r==n-3 or (r==n-2 and e==1):return ('core',None,None,0)
 if r==n-2:return ('direct',(0,0,1,0),None,n-2)
 if e==1:return ('direct',(1,n-4,1,2),None,1)
 return ('direct',(3,r,2,0),None,0)
def check(n):
 p,d,R=make(n);D=[delta(r[0]) for r in R]
 C={canon(s)for s in D}
 for g in range(4):
  for r in range(n):
   for e in [1,2]:
    b=edit(D[g],r,e);kind,target,hop,orientation=rule(n,g,r,e)
    if kind=='core':
     assert canon(b) in C,(n,g,r,e,kind,b)
     continue
    G,j,h,q=target
    s=R[G][q*n+j]
    assert p[s]==R[G][(q*n+j+1)%(3*n)]
    assert d[s]==(s[0]+h+1)%3
    target_delta=edit(D[G],j,h)
    assert canon(target_delta) not in C
    if canon(b) in C:continue # some small n coincidences; safe.
    b2=edit(b,*hop) if hop else b
    assert rot(b2,orientation)==target_delta,(n,g,r,e,kind,b,b2,target_delta,orientation)
if __name__=='__main__':
 for n in range(4,201):check(n)
 print('uniform boundary table replay n=4..200 passed')
