"""Candidate grouped coverage: a single checked embedding of a projected
parent into a hard poset can reject *all* retained comparisons oriented
by that poset, or all eligible deleted comparisons. No proof claims
about the transformed graph until independent replay."""
from pullback_branch_cuts import *
from functools import lru_cache
@lru_cache(maxsize=50000)
def getmaps(P,k,Q,j):return tuple(maps(P,k,Q,j))
def candidate(P,k,b,m,N):
 mode,x,y,*z=m
 if mode=='direct':side,r=z;D=U=c=0
 else:D,U,c,side,r=z
 n=len(P);S=((1<<n)-1)^(D|U);em=list(bits(S));j=k-D.bit_count();Q=induced(P,S)
 if mode!='extra':
  u,v=em.index(x),em.index(y);Q=add(Q,u,v)if side==0 else add(Q,v,u)
 n0=len(Q);B=below(Q)
 D0=sum(1<<i for i in range(n0) if Q[i].bit_count()>n0-j)
 U0=sum(1<<i for i in range(n0) if B[i].bit_count()>=j)
 S0=((1<<n0)-1)^(D0|U0);em0=list(bits(S0))
 q=induced(Q,S0);j0=j-D0.bit_count()
 D1=D|sum(1<<em[i]for i in bits(D0));U1=U|sum(1<<em[i]for i in bits(U0))
 C=cut(P,D1,U1,k)
 if C is None:return
 S1,j1,X,Y,c1,q0=C
 T,h,w=ref_target(r,N);T,h=normalize(T,h)
 if w<b-c1:return
 for f,rev in getmaps(q,j0,T,h):
  p0=below(q0) if rev else q0
  if not all(T[f[i]]>>f[t]&1 for i,row in enumerate(p0)for t in bits(row)):continue
  return (D1,U1,c1,S1,X,Y,T,f,rev,tuple(r[1:]) if r[0]=='node' else repr(r),w)
def cover(C,reps):
 D,U,c,S,X,Y,T,f,rev,r,w=C;em=list(bits(S));index={x:i for i,x in enumerate(em)}
 mask=0
 for j,(x,y)in enumerate(reps):
  if S>>x&1 and S>>y&1:
   u,v=f[index[x]],f[index[y]]
   if T[u]>>v&1 or T[v]>>u&1:mask|=1<<j
  elif eligible(x,y,D,U,S,X,Y):mask|=1<<j
 return mask
def main():
 t=time.monotonic();G=json.load(gzip.open(sys.argv[1],'rt'));N={(s,i):R for s,i,R in G['nodes']};cnt=collections.Counter()
 for s,i,R in G['nodes']:
  if R['rule'][0]!='branch':continue
  P=tuple(R['P']);k=R['k'];b=R['b'];ms=R['rule'][1];reps=[m[1:3]for m in ms]
  candidates={};full=(1<<len(ms))-1;covered=0
  for j,m in enumerate(ms):
   if covered>>j&1:continue
   C=candidate(P,k,b,m,N)
   if C:
    M=cover(C,reps)
    # May fail if normalization moved the first query into a charged cut.
    if M>>j&1:candidates[M]=C;covered|=M;continue
   candidates[1<<j]=None;covered|=1<<j;cnt['fallback']+=1
  # A second greedy pass over the generated masks.
  remaining=full;n=0
  while remaining:
   M=max(candidates,key=lambda w:(w&remaining).bit_count())
   assert M&remaining
   remaining&=~M;n+=1
  cnt['old checks']+=len(ms);cnt['grouped checks']+=n;cnt['branches']+=1
  if cnt['branches']%2000==0:print(cnt,'sec',round(time.monotonic()-t,1),flush=True)
 print(cnt,'sec',time.monotonic()-t)
if __name__=='__main__':main()
