"""Actual successor/buffer replay of residual cube-policy local attachments."""
from itertools import combinations
from agent_verify_double_pair import F,orbit,star,shift,safe,trans
from k6_residual_hypercube_policy import policy
K=6;U=(1,)*K

def verify(T):
 N=len(T)+1;Vw,gap=policy(T);Z={};P={}
 def add(w,z=None):
  Q=orbit(w,K);assert len(Q)==K*N and not set(Q)&set(P)
  for s in Q:
   P[s]=F(s,K)
   if z is not None:Z[s]=z
  return Q
 def attach(w,v):
  assert w!=v and w[1:]==v[1:];z=list(Z[w]);z[(w[0]+1)%K]+=1;z[(v[0]+1)%K]-=1
  assert tuple(z)==Z[v];P[w],P[v]=P[v],P[w]
 X=add((1,)+T);Y=add((3,)+T)
 for i in range(K*N):
  q=((i-1)%(K*N))//N
  Z[X[i]]=shift(star(K,4,3),q);Z[Y[i]]=shift(star(K,3,4),q)
 for q in range(K):w,v=X[q*N],Y[q*N];P[w],P[v]=P[v],P[w]
 W=add((2,)+T,U)
 for q in (0,1):attach(X[q*N],W[q*N])
 V=add(Vw,star(K,1,(1+gap)%K));i=Vw.index(4);q=(1-(T[i-1]+1))%K
 attach(trans(W[i],q,K),trans(V[i],q,K))
 seen=set();s=X[0]
 while s not in seen:
  seen.add(s);v=P[s];z=Z[s];assert safe(s,z,K);zz=list(z);zz[(s[0]+1)%K]+=1;zz[v[-1]]-=1
  assert tuple(zz)==Z[v] and s[1:]==v[:-1];s=v
 assert s==X[0]and seen==set(P)
 return len(P),set(P)
if __name__=='__main__':
 for N in range(6,13):
  L=N-1;C=states=0;seen=set()
  for m in range(L):
   for c in range(3):
    for inds in combinations(range(L-m-1),c):
     tail=[0]*(L-m-1)
     for h in inds:tail[h]=1
     T=(1,)*m+(0,)+tuple(tail)
     if not any(T):continue
     n,S=verify(T);assert not seen&S;seen|=S;C+=1;states+=n
  print(N,C,states,'states and cross-source disjointness PASS',flush=True)
