"""All short new-edge excursions in order-three alphabet extension."""
import itertools,sys,time
def paths(k,a,b,maxgap=2,xmax=3,totalgap=99):
 X=k
 gaps=[t for r in range(maxgap+1)for t in itertools.product(range(k),repeat=r)]
 seen=set()
 for m in range(1,xmax+1):
  for G in itertools.product(gaps,repeat=m-1):
   if sum(map(len,G))>totalgap:continue
   w=(a,b,X)+tuple(c for g in G for c in g+(X,))
   # emitted word W, return to vertex ab.
   WW=w+(a,b)
   labs=tuple(WW[i:i+3]for i in range(len(w)))
   if len(set(labs))!=len(labs):continue
   if any(X not in x for x in labs):continue
   # Old edge after excursion always emits a; can include this first
   # emitted old symbol in each atomic option without losing any order.
   seq=w+(a,)
   if seq in seen:continue
   seen.add(seq)
   counts=[0]*(k+1)
   for c in seq:counts[c]+=1
   if max(counts)-min(counts)>3:continue
   # Pair differences across every internal interval must have width<=3.
   for p,q in itertools.combinations(range(k+1),2):
    d=0;lo=hi=0
    for c in seq:
     d+=(c==p)-(c==q);lo=min(lo,d);hi=max(hi,d)
    if hi-lo>3:break
   else:yield seq,labs
if __name__=='__main__':
 for k in map(int,sys.argv[1:]):
  t=time.monotonic()
  n=sum(sum(1 for _ in paths(k,a,b))for a,b in itertools.product(range(k),repeat=2))
  print(k,n,'options across positions',n*k,'sec',time.monotonic()-t,flush=True)
