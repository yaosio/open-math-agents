"""Rank-lifting test for one-deletion cores; enumerate all compatible liberated
sets of size >=2. For old P cap K, exact liberated A size t, H=P∩N(A).
If H admits q=t-1 mutually compatible additional points from P\H that
are compatible with every H point, alpha(H)<=K-q, excludes exact A.
The old set cap is a certificate, so no optimization of H needed.
Can prove deletion entirely if every A passes; otherwise keep unknown.
"""
import sys,json,time
from pathlib import Path
from global_partial_core_rank_shrink import W,K,ALL,A,elems,has,groups,I
R=json.load(open(sys.argv[1]));out=[]
for j,r in enumerate(R):
 S=r['words'];P=groups(S).get(0,0);M=groups(S);n=len(S);stats=[];found=[]
 for i,s in enumerate(S):
  L=M.get(1<<i,0);nA=pruned=0;hist={};bad=[]
  # Enumerate all ordered increasing compatible subsets of L.
  def rec(L,H,t):
   global nA,pruned
   if t>=2:
    nA+=1
    # Z appendable to every H point.
    Z=P&~H
    for z in elems(H):
     Z&=A[z]
     if Z.bit_count()<t-1:break
    ok=has(Z,t-1)
    q=hist.setdefault(t,[0,0]);q[0]+=1;q[1]+=ok;pruned+=ok
    if not ok and len(bad)<3:bad.append(t)
   for a in elems(L):
    L^=1<<a;rec(L&A[a],H&A[a],t+1)
  rec(L,P,0)
  if nA==pruned:found.append(s)
  stats.append(dict(word=s,liberated=L.bit_count(),all=nA,excluded=pruned,hist=hist))
 print(j,'size',n,'total subsets',sum(q['all'] for q in stats),'excluded',sum(q['excluded'] for q in stats),'complete deletions',found,flush=True)
 out.append(dict(core=j,size=n,complete_deletions=found,stats=stats))
Path(sys.argv[2]).write_text(json.dumps(out))
