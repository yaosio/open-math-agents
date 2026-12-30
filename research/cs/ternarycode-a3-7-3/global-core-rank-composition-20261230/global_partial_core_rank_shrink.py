"""Exact rank-propagation shrinking of proven forbidden partial codes.
If S is a certified forbidden m-set, P=P(S) has alpha<=99-m.
Delete T (k words), B=S\T, and let L=P(B)\P. If alpha(L)<=k then
alpha(P(B))<=alpha(P)+alpha(L)<=99-m+k=99-|B|.
Thus B is itself globally forbidden. No new SAT search is needed.
Iterate k<=3, with actual bitset-compatible-clique threshold enumeration.
"""
import itertools as I,json,sys,time
from pathlib import Path
W=list(I.product(range(3),repeat=7));N=len(W)
def dist(a,b):return sum(x!=y for x,y in zip(W[a],W[b]))
K=[0]*N
for a in range(N):
 for b in range(a+1):
  if dist(a,b)<3:K[a]|=1<<b;K[b]|=1<<a
ALL=(1<<N)-1;A=[ALL^q for q in K]
def elems(z):
 while z:
  p=z&-z;z-=p;yield p.bit_length()-1
def has(P,k):
 if k==0:return True
 if P.bit_count()<k:return False
 while P.bit_count()>=k:
  p=P&-P;P-=p
  if has(P&A[p.bit_length()-1],k-1):return True
 return False
def groups(S):
 M={}
 for w in range(N):
  b=sum(1<<i for i,s in enumerate(S) if K[w]>>s&1)
  M[b]=M.get(b,0)|(1<<w)
 return M
def scan(S,kmax):
 M=groups(S);n=len(S);h=[]
 for k in range(1,kmax+1):
  z=0
  for T in I.combinations(range(n),k):
   q=sum(1<<i for i in T);v=q;L=0
   while v:
    L|=M.get(v,0);v=(v-1)&q
   if not has(L,k+1):
    B=[w for i,w in enumerate(S) if not(q>>i&1)]
    h.append((tuple(S[i] for i in T),L.bit_count(),B))
    z+=1
  if z:return h,k
 return [],None
def main():
 R=json.load(open(sys.argv[1]));report=[]
 for j,r in enumerate(R):
  assert r['verified'];S=sorted(r['words']);init=len(S);steps=[]
  while True:
   h,k=scan(S,3)
   if not h:break
   T,n,B=min(h,key=lambda t:(t[1],t[0]));steps.append(dict(removed=T,liberated=n,eligible=len(h),size=len(B)));S=B
   print('core',j,'shrink',len(S),'T',T,'liberated',n,'alternatives at this k',len(h),flush=True)
  print('core',j,'FINAL',init,'->',len(S),'steps',len(steps),flush=True)
  report.append(dict(original=j,initial=init,size=len(S),words=S,steps=steps))
 Path(sys.argv[2]).write_text(json.dumps(report));print('END')
if __name__=='__main__':main()
