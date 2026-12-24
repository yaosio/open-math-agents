"""Simultaneous tight cut constraints for all small lower/upper cuts.
Compare how many outcome-symmetric openings they reject, with max
deletion as baseline. Uses checked projection and extra-query lemmas.
"""
import json,collections,time,sys
from itertools import combinations
from projection_bound import below,bits,induced,reduce,add,TABLE
from fast_projection import cuts
from max_deletion_constraints import lb

def constraints(P,k,b,M):
 n=len(P);B=below(P);pairs=set((x,y) for x,y in combinations(range(n),2) if not((P[x]|B[x])>>y&1))
 N=len(pairs);tight=0
 for D,U,S,k2,c in cuts(P,k,M):
  if TABLE[S.bit_count()][min(k2,S.bit_count()+1-k2)-1]+c<b:continue
  Q=induced(P,S);v=lb(Q,k2)
  if v+c>b:return 'reject',N,0,tight
  if v+c!=b:continue
  tight+=1
  X=sum(1<<i for i in bits(D) if not(P[i]&~U))
  Y=sum(1<<i for i in bits(U) if not(B[i]&~D))
  index={x:i for i,x in enumerate(bits(S))}
  for a,z in list(pairs):
   m=(1<<a)|(1<<z);bad=False
   if m&S==m:
    x,y=index[a],index[z]
    bad=lb(add(Q,x,y),k2)>v-1 or lb(add(Q,y,x),k2)>v-1
   elif m&D==m:bad=m&X!=m
   elif m&U==m:bad=m&Y!=m
   elif m&D and m&U:bad=True
   elif m&D:bad=not(m&X)
   elif m&U:bad=not(m&Y)
   if bad:pairs.remove((a,z))
  if not pairs:return 'reject',N,0,tight
 return 'unknown',N,len(pairs),tight

if __name__=='__main__':
 M=int(sys.argv[1]) if len(sys.argv)>1 else 2
 A=json.load(open('symmetric-16.json'));stats=collections.Counter();by_depth=collections.defaultdict(collections.Counter);t=time.time()
 for idx,(P,depth,path) in enumerate(A):
  P,k=reduce(tuple(P),8);res,n,s,tight=constraints(P,k,28-depth,M)
  for c in (stats,by_depth[depth]):
   c['states']+=1;c['tight']+=bool(tight);c['rejected']+=res=='reject';c['moves']+=n;c['excluded']+=n-s
  if idx%50==0:print('processed',idx,'sec',round(time.time()-t,1),flush=True)
 print('M',M,dict(stats),'seconds',time.time()-t,flush=True)
 print('by depth',{k:dict(c) for k,c in sorted(by_depth.items())},flush=True)
