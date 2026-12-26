"""All free neighbors of the fixed affine nonstar bridge families.
A rotation/translation of a one-coordinate edit is itself a
one-coordinate edit of the rotated/translated word. Thus every
neighbor orbit occurs by editing one representative, and we
split its pumped run at the edited block exactly."""
from near_symbolic_bases import *
from affine_orbit_conflict import signature
def isstar(z):
 return z==(1,)*5 or sorted(z)==[0,1,1,1,2]
def all_edits(S):
 d=len(S[0][2]);Z=(0,)*d
 for j,(a,l,P)in enumerate(S):
  for y in range(5):
   if y==a:continue
   for k in range(l):
    yield canonseg(S[:j]+[(a,k,Z),(y,1,Z),(a,l-1-k,P)]+S[j+1:])
   for i,p in enumerate(P):
    if not p:continue
    def newseg(r):
     x,b,Q=r;return x,b+Q[i],Q+(Q[i],)
    Z1=Z+(0,)
    for k in range(p):
     L=tuple(x if h<=i else 0 for h,x in enumerate(P))+(0,)
     R=tuple(x if h>i else 0 for h,x in enumerate(P))+(p,)
     yield canonseg(list(map(newseg,S[:j]))+[(a,l+k,L),(y,1,Z1),(a,p-1-k,R)]+list(map(newseg,S[j+1:])))
def main():
 B=json.load(open('base-nonstar-uniform.json'));A={}
 for n,L in B.items():
  nonstar=set()
  for i,e in L:
   for T,z in e[-1]:
    if not isstar(tuple(z)):
     nonstar.add(canonseg([(a,l,tuple(P))for a,l,P in T]))
  Q=set()
  for T in nonstar:
   for V in all_edits(list(T)):
    for S in supports(V):
     if free(tuple(a for a,l,P in S)):Q.add(S)
  A[n]=sorted(Q)
  print(n,'nonstar bridges',len(nonstar),'boundary families',len(Q),'maxbase',max(sum(l for a,l,P in S)for S in Q),'dims',Counter(len(S[0][2])for S in Q),flush=True)
  from verify_sorted_symbolic import expansions
  for N in(17,20,25,30):
   old=set()
   for T in nonstar:
    for w in expansions(T,N):
     for i,x in enumerate(w):
      for y in range(5):
       if y==x:continue
       v=w[:i]+(y,)+w[i+1:]
       if free(v):old.add(key(v))
   new={key(w)for S in Q for w in expansions(S,N)}
   assert old==new,(N,len(old),len(new),len(old-new))
   print(N,'boundary keys',len(new),'exact',flush=True)
 json.dump(A,open('nonstar-boundary-symbolic.json','w'),separators=(',',':'))
if __name__=='__main__':main()
