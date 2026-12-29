"""Exact anchor-conditioned local capacity and pair moment bounds, for all 35 tail projections."""
from itertools import product,combinations
import numpy as np,json,time,sys
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8);ix={tuple(w):i for i,w in enumerate(F)};P=list(product(range(3),repeat=3));D=[[sum(a!=b for a,b in zip(x,y)) for y in P] for x in P];M=[sum(1<<j for j in range(27) if D[i][j]==3) for i in range(27)];triples=[sum(1<<x for x in q) for q in combinations(range(27),3) if all(D[a][b]==3 for a,b in combinations(q,2))]
def bounds(W,no):
 A=np.array(W,dtype=np.int8);dist=np.count_nonzero(F[:,None,:]!=A[None,:,:],axis=2);fixed=np.any(dist==0,axis=1);valid=np.all(dist>=3,axis=1)|fixed
 if no:
  for a,b in combinations(W,2):
   if sum(x!=y for x,y in zip(a,b))==3:
    w=tuple(x if x==y else 3-x-y for x,y in zip(a,b));valid[ix[w]]=False
 V=F[valid];fix=F[fixed];res=[]
 for cc in combinations(range(7),3):
  tail=[j for j in range(7) if j not in cc]
  I=V[:,cc]@np.array([9,3,1]);J=V[:,tail]@np.array([27,9,3,1]);U=[0]*81;L=[0]*81
  for i,j in zip(I,J):U[j]|=1<<int(i)
  for i,j in zip(fix[:,cc]@np.array([9,3,1]),fix[:,tail]@np.array([27,9,3,1])):L[j]|=1<<int(i)
  lo=[];up=[]
  for a,b in zip(L,U):
   l=a.bit_count();u=l
   if l==0:
    if b:u=1
    if b and any(M[i]&b for i in range(27) if b>>i&1):u=2
    if not no and any(q&b==q for q in triples):u=3
   elif l==1:
    i=(a&-a).bit_length()-1;q=M[i]&b&~a
    if q:u=2
    if not no and any(M[j]&q for j in range(27) if q>>j&1):u=3
   elif l==2 and not no:
    ii=[i for i in range(27) if a>>i&1];u+=bool(M[ii[0]]&M[ii[1]]&b&~a)
   lo.append(l);up.append(u)
  # pair moment min/max exact dynamic programming for 100 total words; min greedy marginal increments.
  inc=sorted(k for l,u in zip(lo,up) for k in range(l,u));need=100-sum(lo)
  if need>len(inc):return None
  mn=sum(l*(l-1)//2 for l in lo)+sum(inc[:need])
  # Upper integer moment via max of dynamic program (small caps).
  dp=np.full(101,-10000,dtype=np.int32);dp[0]=0
  for l,u in zip(lo,up):
   q=np.full(101,-10000,dtype=np.int32)
   for k in range(l,u+1):
    if k:q[k:]=np.maximum(q[k:],dp[:-k]+k*(k-1)//2)
    else:q=np.maximum(q,dp)
   dp=q
  res.append(dict(coords=cc,lo=lo,up=up,min_pairs=mn,max_pairs=int(dp[100])))
 return res
if __name__=='__main__':
 no=bool(int(sys.argv[1]));n=int(sys.argv[2]);J=json.load(open('/tmp/a373-five-anchor-patterns.json')) if n==5 else [dict(words=w,triangle=False) for w in json.load(open(f'/tmp/a373-eight-anchor-{int(no)}.json'))['classes'][:30]]
 out=[];t=time.monotonic()
 for i,r in enumerate(J):
  if no and r['triangle']:continue
  a=bounds(r['words'],no)
  if a is None:print('capacity impossible',i);continue
  lo=sum(x['min_pairs'] for x in a);hi=sum(x['max_pairs'] for x in a);out.append(dict(i=i,lo=lo,hi=hi,projections=a));print(i,'sum pair lower',lo,'max',hi,'range',min(x['min_pairs'] for x in a),max(x['min_pairs'] for x in a),flush=True)
 json.dump(out,open(f'/tmp/a373-anchor-projection-resource-{n}-{int(no)}.json','w'));print('seconds',time.monotonic()-t)
