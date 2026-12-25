"""Enumerate exact missing permutations of a near-universal word by
pruning each branch whose remaining alphabet is already fully embeddable."""
from pathlib import Path
import sys,itertools
import numpy as np
from two_insert import all_dp
def missing(w):
 A=sorted(set(w));n=len(A);L=len(w);M=(1<<n)-1;D=all_dp(w,A)
 nxt=[[L+1]*n for _ in range(L+2)];ix={x:i for i,x in enumerate(A)}
 for p in range(L-1,-1,-1):nxt[p]=nxt[p+1][:];nxt[p][ix[w[p]]]=p+1
 R=[]
 def walk(S,p,pre):
  if p>L:
   for rest in itertools.permutations(A[j]for j in range(n)if S>>j&1):R.append(pre+list(rest))
   return
  if D[p,S]<=L:return
  q=S
  while q:
   j=(q&-q).bit_length()-1;q^=1<<j
   walk(S^(1<<j),nxt[p][j],pre+[A[j]])
 walk(M,0,[])
 return R
if __name__=='__main__':
 for p in sys.argv[1:]:
  W=list(map(int,Path(p).read_text().split()));M=missing(W);print(p,len(M))
  for w in M:print(''.join(chr(x+64)for x in w))
