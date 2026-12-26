"""Two-pair unique-one candidate, avoiding overlap with ordinary binary markers."""
from agent_verify_double_pair import F,orbit,star,shift,safe,trans
from agent_double_pair_sparse import free,key
K=6;ones=(1,)*K

def verify(N):
 Z={};P={};A={}
 def add(name,w,z=None):
  A[name]=w;Q=orbit(w,K)
  assert len(Q)==K*N,(name,w,'short');assert not set(Q)&set(P),(name,w,'collision',A)
  for s in Q:
   P[s]=F(s,K)
   if z is not None:Z[s]=z
  return Q
 def pair(name,x,y,Zx,Zy):
  X,Y=add(name+'X',x),add(name+'Y',y)
  for i in range(K*N):
   q=((i-1)%(K*N))//N;Z[X[i]]=shift(Zx,q);Z[Y[i]]=shift(Zy,q)
  for q in range(K):
   w,v=X[q*N],Y[q*N];P[w],P[v]=P[v],P[w]
  return X,Y
 def swap(w,v):
  assert w!=v and w[1:]==v[1:];z=list(Z[w]);z[(w[0]+1)%K]+=1;z[(v[0]+1)%K]-=1
  assert tuple(z)==Z[v],(w,v,Z[w],Z[v],z);P[w],P[v]=P[v],P[w]
 X,Y=pair('p',(1,)+(0,)*(N-1),(3,)+(0,)*(N-1),star(K,4,3),star(K,3,4))
 W=add('W',(2,)+(0,)*(N-1),ones)
 for q in (0,1):swap(X[q*N],W[q*N])
 # Q second pair at phase3. Use first shifted 1 to transfer back to uniform R.
 tail=W[3][1:];PX,PY=pair('q',(5,)+tail,(1,)+tail,star(K,2,1),star(K,1,2))
 for q in (0,1):swap(PX[q*N],W[q*N+3])
 Rw=(2,5,0,1)+(0,)*(N-4);R=add('R',Rw,ones)
 i=PY[0].index(1,1)
 assert PY[i][0]==1
 swap(PY[i],R[i+3])
 # R edit index2 zero→4 (gap4), then index4 zero→2 (gap2) returns uniform.
 Vw=Rw[:2]+(4,)+Rw[3:];Hw=Vw[:4]+(2,)+Vw[5:]
 assert free(Vw,K) and free(Hw,K)
 V=add('V',Vw,star(K,1,5));H=add('H',Hw,ones)
 swap(R[2],V[2]);swap(trans(V[4],4,K),trans(H[4],4,K))
 assert set(P)==set(P.values())==set(Z)
 seen=set();s=X[0]
 while s not in seen:
  seen.add(s);v=P[s];z=Z[s];assert safe(s,z,K),(s,z);zz=list(z);zz[(s[0]+1)%K]+=1;zz[v[-1]]-=1
  assert s[1:]==v[:-1] and tuple(zz)==Z[v],(s,z,v,Z[v],zz);s=v
 assert s==X[0]and seen==set(P),(len(seen),len(P))
 return A
if __name__=='__main__':
 for n in (5,6,7,8,10,30,100):
  try:print(n,verify(n))
  except AssertionError as e:print('FAIL',n,e);break
