"""Explicit variable-buffer pair gadget for isolated A_w, A_(w+1).
No full state enumeration. Each A_w is ICR orbit of 0^(n-w)3^w."""
import sys,json
k=5
def encode(w):return sum(a*k**(len(w)-1-j)for j,a in enumerate(w))
def decode(s,n):return [s//k**(n-1-j)%k for j in range(n)]
def orbit(n,w):
 m=k**(n-1);F=lambda s:s%m*k+(s//m+1)%k
 s=encode([0]*(n-w)+[3]*w);q=[s];a=F(s)
 while a!=s:q.append(a);a=F(a)
 return q
def rot(z,t):return tuple(z[(a-t)%5]for a in range(5))
def gadget(n,w):
 A=orbit(n,w);B=orbit(n,w+1);m=k**(n-1);F=lambda s:s%m*k+(s//m+1)%k
 if set(A)&set(B):return None,'same orbit'
 pp={s:F(s)for s in A+B};buf={}
 # For the full orbit, phase at switch n-w-1; A and B swap
 # each of the five translates of this phase.
 t=n-w-1
 for j,q in enumerate([A,B]):
  z0=[(0,1,1,1,2),(2,1,1,1,0)][j]
  for i,s in enumerate(q):
   a,phase=divmod(i,n);z=rot(z0,a+(phase>t))
   buf[s]=z
 def trans(s,a):return encode([(x+a)%5 for x in decode(s,n)])
 pairs=[]
 for a in range(5):
  s=trans(A[t],a);u=trans(B[t],a)
  assert s%m==u%m and s!=u
  pp[s],pp[u]=pp[u],pp[s];pairs.append((s,u))
 # Exact test actual buffer transitions and interval bounds.
 for s,z in buf.items():
  H=[decode(s,n).count(a)+z[a] for a in range(5)]
  if any(x>n for x in H)or any(not 2<=H[a]+H[(a+1)%5]<=n+2 for a in range(5)):
   return None,('unsafe',s,z,H)
  t0=pp[s];a=(s//m+1)%5;b=t0%5;z1=list(z);z1[a]+=1;z1[b]-=1
  if tuple(z1)!=buf[t0]:return None,('transition',s,t0,z,buf[t0],z1)
 rem=set(pp);cycles=[]
 while rem:
  s=min(rem);q=[s];rem.remove(s);a=pp[s]
  while a!=s:q.append(a);rem.remove(a);a=pp[a]
  cycles.append(q)
 return {'buffers':buf,'next':pp,'cycles':cycles,'pairs':pairs,'lengths':[len(A),len(B)]},'ok'
if __name__=='__main__':
 for n in range(5,41):
  good=bad=0
  for w in range(1,n//2):
   d,s=gadget(n,w)
   if d:
    assert len(d['cycles'])==1,(n,w,[len(q)for q in d['cycles']]);good+=1
   else:
    bad+=1
    if n%2!=0 or w!=n//2-1:print('unexpected',n,w,s);raise SystemExit(1)
  print(n,'full pairs ok',good,'half pair failures',bad,flush=True)
