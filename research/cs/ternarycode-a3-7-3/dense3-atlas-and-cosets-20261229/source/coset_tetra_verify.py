from itertools import product,permutations,combinations
F=list(product(range(3),repeat=3))
def norm(v):
 v=tuple(x%3 for x in v);a=next(x for x in v if x);return tuple(x*a%3 for x in v)
P=sorted({norm(v) for v in F if any(v)});ix={v:i for i,v in enumerate(P)}
T=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
G=[]
for p in permutations(range(4)):
 A=[[(T[p[j+1]][i]-T[p[0]][i])%3 for j in range(3)] for i in range(3)]
 G.append(tuple(ix[norm(tuple(sum(A[i][j]*v[j] for j in range(3)) for i in range(3)))] for v in P))
assert len(set(G))==24
U=set(combinations(range(13),7));R=[]
while U:
 s=min(U);U-={tuple(sorted(g[i] for i in s)) for g in G};R.append(s)
def rows(s):
 N={(0,0,0)}|{tuple(d*x%3 for x in P[i]) for i in s for d in (1,2)}
 return {tuple(int(tuple((x-y)%3 for x,y in zip(t,u)) in N) for u in T) for t in F}
assert len(R)==106
live=[s for s in R if (1,1,1,1) not in rows(s)]
assert len(live)==12
print('tetra classes',len(R),'exact ball row exclusions',len(R)-len(live),'live',live)
import numpy as np
T=np.array(T,dtype=np.int16);W=np.array(list(product(range(3),repeat=7)),dtype=np.int16)
V4=np.array(list(product(range(3),repeat=4)),dtype=np.int16);D=np.count_nonzero(W,axis=1);roots=[(1,0),(0,1),(-1,-1)]
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1])
def det(A):
 n=len(A);x=y=0
 for p in permutations(range(n)):
  z=(1,0)
  for i in range(n):z=mul(z,A[i][p[i]])
  sign=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n));x+=sign*z[0];y+=sign*z[1]
 return x,y
counts=np.array([(a,b,c,100-a-b-c) for a in range(19,82) for b in range(19,82) for c in range(19,82) if 19<=100-a-b-c<=81],dtype=np.int64)
for s,num,expected_det,expected_res in [
 ((0,1,5,7,8,9,12),457,[457,118849,35893993,20734801],6136),
 ((0,1,5,8,10,11,12),456,[456,117936,12258816,48100096],26664)]:
 H=np.array([P[i] for i in s]).T;syn=W@H.T%3;L=W[np.all(syn==0,axis=1)];assert len(L)==81
 weights=[int(np.count_nonzero(v@H%3)) for v in [np.ones(3,dtype=int),*np.eye(3,dtype=int)]]
 # Only the elementary face cap81 is used; weight>5 imposes no additional face bound here.
 lo=[19 if w<=5 else 0 for w in weights]
 counts=np.array([(a,b,c,100-a-b-c) for a in range(lo[0],82) for b in range(lo[1],82) for c in range(lo[2],82) if lo[3]<=100-a-b-c<=81],dtype=np.int64)
 bas=[];span={(0,)*7}
 for w in L:
  if tuple(w) not in span:
   bas.append(w);span={tuple((np.array(t)+d*w)%3) for t in span for d in range(3)}
  if len(span)==81:break
 assert len(bas)==4
 coeff={tuple(v):u for u,v in zip(V4,V4@np.array(bas)%3)}
 rep=[W[np.flatnonzero(np.all(syn==a,axis=1))[0]] for a in T];shifts={}
 for i,j in product(range(4),repeat=2):
  Z=W[(D>=1)&(D<=2)&np.all(syn==(T[j]-T[i])%3,axis=1)]
  shifts[i,j]=[coeff[tuple((v+rep[i]-rep[j])%3)] for v in Z]
 Q=np.array([[len(shifts[i,j]) for j in range(4)] for i in range(4)])
 mins=[10**30]*4
 for a in V4[1:]:
  B=[]
  for i in range(4):
   row=[]
   for j in range(4):
    vals=[roots[int(a@u%3)] for u in shifts[i,j]]
    row.append((100*sum(x for x,y in vals)+(num if i==j else 0),100*sum(y for x,y in vals)))
   B.append(row)
  for k in range(1,5):
   x,y=det([r[:k] for r in B[:k]]);assert y==0 and x>0
   mins[k-1]=min(mins[k-1],x)
 assert mins==expected_det
 RR=np.array(sorted(rows(s)),dtype=int)
 C=counts[np.all(counts@RR.T<=81,axis=1)];assert len(C)==2925;print('weights',weights,'occupancy count',len(C))
 val=100*np.einsum('ij,jk,ik->i',C,Q,C)-num*(8100-np.sum(C*C,axis=1));assert int(val.min())==expected_res>0;print('actual min',int(val.min()), 'at',C[np.argmin(val)].tolist())
 print('excluded',s,'Q',Q.tolist(),'det minima',mins,'residual',int(val.min()))
