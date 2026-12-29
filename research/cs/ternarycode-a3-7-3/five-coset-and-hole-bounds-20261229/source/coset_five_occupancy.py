"""Exact occupancy generation, using complement inequalities from total100.
No numerical relaxation. Cut first four loops using lower bounds from four-coset rows."""
from pathlib import Path
s=Path(__file__).with_name('coset_five_normalization.py').read_text();exec(s[:s.index('cache={}')])
def counts(T,s):
 R=tuple(sorted(ballrows(T,s)|facerows(T,s)));A=np.array(R,dtype=np.int64)
 lo=np.ones(5,dtype=np.int64)
 for r in A:
  if r.sum()==4:lo[np.flatnonzero(r==0)[0]]=19
 # permute to place smallest lower bounds last, but vectorize innermost.
 perm=sorted(range(5),key=lambda i:-lo[i]);L=lo[perm];RR=A[:,perm]
 chunks=[]
 for a in range(int(L[0]),min(81,100-int(L[1:].sum()))+1):
  for b in range(int(L[1]),min(81,100-a-int(L[2:].sum()))+1):
   for c in range(int(L[2]),min(81,100-a-b-int(L[3:].sum()))+1):
    q=100-a-b-c;low=max(int(L[3]),q-81);hi=min(81,q-int(L[4]))
    if low>hi:continue
    U=np.arange(low,hi+1,dtype=np.int64)
    # each row is affine in d; derive interval exactly, no matrix per d.
    base=RR[:,:3]@np.array([a,b,c])+RR[:,4]*q;diff=RR[:,3]-RR[:,4]
    if np.any((diff==0)&(base>81)):continue
    ub=81-base[diff==1];lb=base[diff==-1]-81
    if len(ub):hi=min(hi,int(ub.min()))
    if len(lb):low=max(low,int(lb.max()))
    if low>hi:continue
    U=np.arange(low,hi+1,dtype=np.int64);Z=np.column_stack([np.full(len(U),a),np.full(len(U),b),np.full(len(U),c),U,q-U])
    chunks.append(Z[:,np.argsort(perm)])
 if not chunks:return np.empty((0,5),dtype=np.int64),lo
 C=np.concatenate(chunks);assert np.all(C@A.T<=81) and np.all(C.sum(axis=1)==100)
 return C,lo
if __name__=='__main__':
 J=json.load(open('/tmp/a373-coset-five-normalization.json'));cache={};out=[];t=time.monotonic()
 for i,r in enumerate(J):
  if r['kind']!='live':continue
  T=base+[tuple(r['type'])];s=tuple(r['s']);rr=tuple(sorted(ballrows(T,s)|facerows(T,s)))
  if rr not in cache:
   A=np.array(rr,dtype=np.int64);lo=[19 if any(sum(v)==4 and not v[k] for v in rr) else 1 for k in range(5)]
   cache[rr]=lo
  lo=cache[rr];out.append((sum(lo),i,lo))
 print('lower bound sums',sorted(Counter(x[0] for x in out).items()) if False else {k:sum(x[0]==k for x in out) for k in sorted({x[0] for x in out})})
 print('top 12',sorted(out,reverse=True)[:12])
 json.dump(sorted(out,reverse=True),open('/tmp/a373-coset-five-occupancy-order.json','w'));print('secs',time.monotonic()-t)
