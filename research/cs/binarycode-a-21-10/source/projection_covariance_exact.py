# Exact integer covariance profiles and certified generalized eigenvalue intervals.
from itertools import product,combinations_with_replacement
T=[(1,1,1),(1,-1,1),(1,1,-1),(1,-1,-1)]
P=[(10,10,18),(10,12,18),(10,14,18),(10,16,16),(12,12,18),(12,14,16),(14,14,14)]
Z=(0,)*6
pairs=[(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]
modes=[]
for t in T:
 s=set()
 for sign in [-1,1]:
  for r in product(*[(0,) if sign*x==1 else (-1,1) for x in t]):s.add(tuple(r[i]*r[j] for i,j in pairs))
 modes.append(s)
cache={}
def sums(i,n):
 if (i,n) in cache:return cache[i,n]
 if not n:return {Z}
 s={tuple(a+b for a,b in zip(x,y)) for x in sums(i,n-1) for y in modes[i]};cache[i,n]=s;return s
def trace(M):return sum(M[i][i] for i in range(3))
def det3(M):
 return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
def matmul(A,B):return [[sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
D=1024
def upper_eig(C,H,maxpositive):
 def positive(t):
  M=[[D*C[i][j]-t*H[i][j] for j in range(3)] for i in range(3)]
  coeff=[1,-trace(M),sum(M[i][i]*M[j][j]-M[i][j]**2 for i,j in ((0,1),(0,2),(1,2))),-det3(M)]
  signs=[v>0 for v in coeff if v];return sum(a!=b for a,b in zip(signs,signs[1:]))
 lo=-1;hi=100*D;assert positive(hi)<=maxpositive
 while lo+1<hi:
  t=(lo+hi)//2
  if positive(t)<=maxpositive:hi=t
  else:lo=t
 return hi
for a,b,c in P:
 t=(a+b-c)//2;n=[21-a-b+t,a-t,b-t,t];x=21-2*a;y=21-2*b;z=21-2*c
 H=[[21,x,y],[x,21,z],[y,z,21]];det=det3(H);adj=[[441-z*z,y*z-21*x,x*z-21*y],[y*z-21*x,441-y*y,x*y-21*z],[x*z-21*y,x*y-21*z,441-x*x]];A=set()
 for miss in range(4):
  if not n[miss]:continue
  s={Z}
  for i in range(4): s={tuple(a+b for a,b in zip(x,y)) for x in s for y in sums(i,n[i]-(i==miss))}
  A|=s
 frob=0;survivors=[];minvar=None
 for v in A:
  C=[[0]*3 for _ in range(3)]
  for value,(i,j) in zip(v,pairs): C[i][j]=C[j][i]=4*value
  N=matmul(adj,C);tr=trace(N);tr2=sum(N[i][j]*N[j][i] for i in range(3) for j in range(3))
  if 18*tr2+(400*det-tr)**2>18*8380*det*det:continue
  frob+=1
  u2=upper_eig(C,H,1);u3=upper_eig(C,H,0)
  d2=20*D-u2;d3=20*D-u3
  # Minimize the convex lower bound over actual deviations >= d2,d3.
  # Multiply by 18*19*D^2 to keep every comparison integer.
  if d2<=0: val=0
  elif 19*d3 < -d2: val=18*20*d2*d2
  else: val=19*(18*(d2*d2+d3*d3)+(d2+d3)**2)
  if minvar is None or val<minvar:minvar=val
  if val<=380*18*19*D*D:survivors.append(v)
 print((a,b,c),'covariances',len(A),'frobPass',frob,'rigorousSurvivors',len(survivors),'minCertifiedVariance',minvar/(18*19*D*D) if minvar is not None else None,flush=True)
 with open('a21-binary-code/experiments/projection-survivors-'+str(a)+'-'+str(b)+'-'+str(c)+'.txt','w') as f:
  for v in sorted(survivors):f.write(' '.join(map(str,v))+'\n')
