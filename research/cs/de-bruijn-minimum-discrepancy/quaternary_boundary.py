from quaternary_structural_color import *
# Listed from each core-adjacent first orbit to forced endpoint.
paths=[
 [('21',3)],
 [('3233',1),('21233',3),('2122',2),('2032',1),('201',3)],
 [('111',0),('1132',2),('23132',0),('20032',1),('2001',3)],
 [('111',0),('102',3)],
 [('31012',1),('13012',3)],
 [('31012',1),('33212',3),('2212',0),('1312',3)],
]
# root sources: core word in terms of padding digit and fixed prefix/suffix.
# start (2^N, depth0), (0301^{N-3},d2), (3 0^{N-2}3,d2), (0^{N-3}100,d3).
def roots(N):
 return [( (2,)*N, 0, 3),((0,3,0)+(1,)*(N-3),2,1),
 ((3,)+(0,)*(N-2)+(3,),2,1),((0,)*(N-3)+(1,0,0),3,2)]
def pad(N,p):return (0,)*(N-len(p))+tuple(map(int,p))
def edit(d,j,e):
 a=list(d);a[j]=(a[j]-e)%4;a[(j+1)%len(d)]=(a[(j+1)%len(d)]+e)%4;return tuple(a)
def edge(N,p,q,e):
 a,b=pad(N,p),pad(N,q);target=min(b[i:]+b[:i]for i in range(N))
 return [(j, next(r for r in range(N)if (c:=edit(a,j,e))[r:]+c[:r]==target))for j in range(N)if min((c:=edit(a,j,e))[r:]+c[:r]for r in range(N))==target]
if __name__=='__main__':
 for N in range(9,30):
  sp=spine(N)
  # Check fixed-depth compatibility independently, by actually canonicalizing the orbit.
  for path in paths:
   for pat,c in path:
    d=pad(N,pat);a=[0]*N
    for i in range(1,N):a[i]=(a[i-1]-d[i])%4
    a=tuple(a);assert canon(a)==min(d[i:]+d[:i]for i in range(N))
    assert color(a,N,sp)==c,(N,pat,c,color(a,N,sp))
   for (p,cp),(q,cq) in zip(path,path[1:]):
    E=edge(N,p,q,(cp-cq)%4)
    assert E,(N,p,q,cp,cq)
    if N==12:print(p,cp,'->',q,cq,'operation',E)
  # Core anchors: actual depth and unused source verification.
  D,P,_=seven_core(N)
  for (u,du,v0),i in zip(roots(N),[0,1,2,4]):
   sn=lambda a:sum(x*4**(N-1-j) for j,x in enumerate(a))
   s=sn(u);assert D[s]==du and P[s]==s%(4**(N-1))*4+(s//(4**(N-1))+1)%4
   v=(v0,)+u[1:];t=pad(N,paths[i][0][0]);assert canon(v)==min(t[j:]+t[:j]for j in range(N))
   assert paths[i][0][1]==(u[0]+1)%4
 print('boundary templates checked N9..29')
