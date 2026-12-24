"""Floyd's exact second-smallest/second-largest formula for initial posets.
Reference: Tang & Sun arXiv:2612.27009, Lemma 7, credits Floyd via Knuth.
"""
from projection_bound import below
def exact_extreme(P,k):
 n=len(P)
 if k>n+1-k:P,k=below(P),n+1-k
 B=below(P)
 roots=[i for i in range(n) if not B[i]]
 r=len(roots)
 if k==1:return r-1
 if k!=2:return None
 Q=sum(1<<sum(b==1<<i for b in B) for i in roots)
 return r-2+(Q-1).bit_length()
if __name__=='__main__':
 import lzma,collections
 counts=collections.Counter()
 with lzma.open('upstream-cremer/data/groundtruth_table.tsv.xz','rt') as f:
  for line in f:
   n,k,v,ss,_,__,kind,*_=line.rstrip().split('\t')
   n,k,v=map(int,(n,k,v))
   if k>2 or kind!='exact':continue
   P=tuple(int(s,16) for s in ss.split(','))
   found=exact_extreme(P,k);assert found==v,(P,k,found,v);counts[(n,k)]+=1
 print('all matched',sum(counts.values()),dict(counts))
