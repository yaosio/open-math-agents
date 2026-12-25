"""Exact one-symbol reinsertion into a fixed projected word.
For each prefix set S, the insertion must hit a single integer gap interval
[worst earliest prefix end, worst latest suffix start]. Greedy interval
stabbing is optimal. All data are integer symbols.
"""
import itertools,time,sys
from pathlib import Path
def dp(seq,alphabet):
 n=len(alphabet);L=len(seq);idx={v:i for i,v in enumerate(alphabet)}
 nxt=[[L+1]*n for _ in range(L+2)]
 for p in range(L-1,-1,-1):
  nxt[p]=nxt[p+1][:];nxt[p][idx[seq[p]]]=p+1
 f=[0]*(1<<n)
 for S in range(1,1<<n):
  q=S;z=0
  while q:
   j=(q&-q).bit_length()-1;q^=1<<j
   z=max(z,nxt[f[S^(1<<j)]][j])
  f[S]=z
 return f
def one(base,r,alphabet):
 f=dp(base,alphabet);g=dp(base[::-1],alphabet);M=len(f)-1;L=len(base)
 I=[(f[S],L-g[M^S])for S in range(M+1)]
 if any(a>b for a,b in I):return None,None
 hit=[]
 for a,b in sorted(set(I),key=lambda x:x[1]):
  if not hit or hit[-1]<a:hit.append(b)
 R=[]
 for p in range(L+1):
  if p in hit:R.append(r)
  if p<L:R.append(base[p])
 assert dp(R,sorted(alphabet+[r]))[-1]<=len(R)
 return R,hit
if __name__=='__main__':
 for src in sys.argv[1:]:
  seq=list(map(int,Path(src).read_text().split()));A=sorted(set(seq));print(src,'length',len(seq),'symbols',len(A),'complete',dp(seq,A)[-1]<=len(seq),flush=True)
  best=10000
  for r in A:
   base=[x for x in seq if x!=r];R,hit=one(base,r,[x for x in A if x!=r])
   if R is None:print(r,'impossible',flush=True);continue
   print(r,'base',len(base),'hits',len(hit),'total',len(R),flush=True)
   if len(R)<best:
    best=len(R);Path(f'one-{Path(src).stem}-{best}.txt').write_text(' '.join(map(str,R))+'\n')
