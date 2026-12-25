"""Structured nonadditive lift of the 5-coordinate binary parity hyperplane.
For each even a in F2^5, all b in F2^5 occur as first five symbols a+2b.
Omitted pair label z=L_a b+c_a over F2^4. Common-slope case exact,
up to coordinate and output-symbol permutations; can also vary slopes.
"""
from itertools import combinations,permutations,product
from pathlib import Path
import time,sys
A=[a for a in range(32)if a.bit_count()%2==0];star=1
cols=sorted(a|(b<<2)for a in range(1,4)for b in range(1,4))
def span(v):
 S={0}
 for x in v:S|={y^x for y in S}
 return S
def unary(L,i):
 # distances to the new point (a*=1,b*=0,z*=0).
 return [c for c in range(16) if all((x&3)!=0 and (x>>2)!=0 for x in (c,c^L[i])) and all(c^L[j] and c^L[j]^L[i] for j in range(5)if j!=i)]
def transform(S,p,q,flip):
 return tuple(sorted((p[v&3] | (q[v>>2]<<2)) if not flip else (q[v>>2] | (p[v&3]<<2)) for v in S))
maps=[(0,)+p for p in permutations((1,2,3))]
Ss=[S for S in combinations(cols,5)if S==min(transform(S,p,q,flip)for p in maps for q in maps for flip in (0,1))]
print('slope types',len(Ss),Ss,flush=True)
def build(L):
 # Fixed linear map slope in every component, but arbitrary offsets.
 N=len(A);D=[];C=[[0]*N for _ in A]
 for a in A:
  s=a^star;D.append(sum(1<<c for c in unary(L,s.bit_length()-1))if s.bit_count()==1 else 65535)
 for i,a in enumerate(A):
  for j,b in enumerate(A):
   q=a^b
   if q.bit_count()==2:
    S=span(L[k]for k in range(5)if q>>k&1)
    C[i][j]=sum(1<<s for s in range(16)if s not in S)
 return D,C
def solve(D,C):
 N=len(D);nodes=0
 def prop(D):
  # Arc consistency on 16 offset values.
  Q=[(i,j)for i in range(N)for j in range(N)if C[i][j]]
  while Q:
   i,j=Q.pop();a=D[i];b=D[j];v=a;new=0
   while v:
    z=v&-v;u=z.bit_length()-1;v^=z
    T=C[i][j];good=False
    while T:
     q=T&-T;t=q.bit_length()-1;T^=q
     if b>>(u^t)&1:good=True;break
    if good:new|=z
   if not new:return False
   if new!=a:
    D[i]=new
    Q.extend((k,i)for k in range(N)if k!=j and C[k][i])
  return True
 def rec(D):
  nonlocal nodes;nodes+=1
  if not prop(D):return None
  i=min((i for i in range(N)if D[i].bit_count()>1),key=lambda i:D[i].bit_count(),default=None)
  if i is None:return [x.bit_length()-1 for x in D]
  v=D[i]
  while v:
   z=v&-v;v^=z;E=D[:];E[i]=z
   g=rec(E)
   if g is not None:return g
  return None
 return rec(D),nodes

def pair_unary(L,a,i,t):
 # u has a=e_i,b=0, omitted pair t. Delete (a,b)=(0,0).
 q=a^(1<<i)
 if q.bit_count()!=1:return 65535
 j=q.bit_length()-1
 D=0
 for c in range(16):
  ok=True
  for b in range(32):
   if a==0 and b==0:continue
   r=(q|b).bit_count()
   if r>=3:continue
   z=c^t
   for x in range(5):
    if b>>x&1:z^=L[x]
   if r==1 and ((z&3)==0 or (z>>2)==0):ok=False;break
   if r==2 and z==0:ok=False;break
  if ok:D|=1<<c
 return D
start=time.monotonic();nodes=0;total=0
for L in Ss:
 _,C=build(L);before=nodes
 for i,j in combinations(range(5),2):
  U=[pair_unary(L,a,i,0)for a in A]
  for t in range(1,16):
   D=[u&pair_unary(L,a,j,t)for a,u in zip(A,U)]
   total+=1
   if not all(D):continue
   ans,cnt=solve(D,C);nodes+=cnt
   if ans is not None:
    code=[]
    for a,c in zip(A,ans):
     for b in range(32):
      if a==0 and b==0:continue
      z=c
      for k in range(5):
       if b>>k&1:z^=L[k]
      code.append(''.join(str((a>>k&1)+2*(b>>k&1))for k in range(5))+str(z&3)+str(z>>2))
    for k,z in [(i,0),(j,t)]:code.append(''.join('1'if h==k else '0'for h in range(5))+str(z&3)+str(z>>2))
    assert len(code)==513 and len(set(code))==513 and all(sum(x!=y for x,y in zip(a,b))>=3 for a,b in combinations(code,2))
    Path('answer-7-3-affine-component-repair.txt').write_text('\n'.join(code)+'\n');print('FOUND',len(code),L,i,j,t,ans);sys.exit()
 print('slope',L,'cases',total,'nodes',nodes-before,'time',time.monotonic()-start,flush=True)
print('EXACT common-slope repair',total,'nodes',nodes,'seconds',time.monotonic()-start)
