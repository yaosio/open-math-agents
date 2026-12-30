"""Optimize deletion order using exact dual deficits on newly allowed
vertices. Start from a valid 99-subcode of a recent near seed; guided
greedy deletion based on incremental dual loss, recalculate LP when
successful. A failed/capped LP is only a heuristic reason to retain
a word, not a proof. All final outputs independently verified.
"""
import sys,json,random
from pathlib import Path
from global_unrestricted_anticode_conditional_dual import K,rows,N,bits,blocked,du
rng=random.Random(293);out=[]
for j,path in enumerate(sys.argv[2:]):
 A=list(map(int,Path(path).read_text().split()));S=[]
 for w in A:
  if all(not(K[w]>>v&1) for v in S):S.append(w)
 assert len(S)>=98
 r=du(S)
 if r is None:print('initial LP not excluded',j,flush=True);continue
 old=len(S);S=r['words'];failed=set();n=1
 while True:
  c=[0]*N
  for h,v in r['dual']:
   for a in rows[h]:c[a]+=v
  B=blocked(S);order=[]
  for w in S:
   if w in failed:continue
   Q=[v for v in S if v!=w];new=B&~blocked(Q)
   loss=sum(max(0,r['scale']-c[v]) for v in bits(new))
   order.append((loss,new.bit_count(),rng.random(),w,Q))
  if not order:break
  _,_,_,w,Q=min(order)
  n+=1;t=du(Q)
  if t is None:failed.add(w);continue
  r=t;S=t['words'];print(j,'size',len(S),'bound',t['upper']/t['scale'],'trials',n,flush=True)
 out.append(r);print('FINAL',j,old,'->',len(S),'upper',r['upper']/r['scale'],'trials',n,flush=True)
 Path(sys.argv[1]).write_text(json.dumps(out))
