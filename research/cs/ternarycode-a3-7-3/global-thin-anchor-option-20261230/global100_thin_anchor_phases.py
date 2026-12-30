"""Extract aligned near100 word sets from prior exact anchored phases;
choose distinct diverse sets, derive thin occupancy and selector phases.
All hints optional. Axis3/6 swap matches new normalized D3 pair.
"""
import itertools as I,json,sys,collections
W=list(I.product(range(3),repeat=7));ix={w:i for i,w in enumerate(W)}
M=json.load(open(sys.argv[1]));X=json.load(open(sys.argv[2]))['X'];A=json.load(open(sys.argv[3]));R=list(map(set,A['reps']));data=[]
for l in open(sys.argv[4]):
 n,*v=map(int,l.split());assert n==len(v);S={x-1 for x in v if 0<x<=2187};Q=set()
 for i in S:
  w=list(W[i]);w[3],w[6]=w[6],w[3];Q.add(ix[tuple(w)])
 if len(Q)!=100 or not any(r<=Q for r in R):continue
 if Q not in data:data.append(Q)
out=[];n=min(len(data),int(sys.argv[6]))
while len(out)<n:
 q=max(data,key=lambda s:min((len(s^z) for z in out),default=200));out.append(q);data.remove(q)
with open(sys.argv[5],'w') as f:
 for Q in out:
  C={}
  for k in (4,5):
   for T in I.combinations(range(7),k):C[T]=collections.Counter(tuple(W[i][j] for j in T) for i in Q)
  h=[]
  for T,p,u in M['occ']:
   v=C[tuple(T)][tuple(p)];h.extend(z if v>=i+1 else -z for i,z in enumerate(u))
  for T,p,u in M['binary']:
   v=C[tuple(T)][tuple(p)];h.extend(z if v>>i&1 else -z for i,z in enumerate(u))
  h.extend(x if i in Q else -x for i,x in enumerate(X))
  j=next(k for k,r in enumerate(R) if r<=Q);h.extend(x if k==j else -x for k,x in enumerate(A['selectors']))
  D={}
  for v in h:D.setdefault(abs(v),v)
  h=list(D.values());print(len(h),*h,file=f)
print('distinct anchored phase hints',len(out))
