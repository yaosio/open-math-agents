"""Disconnected-flow relaxation replaced by exact connected-walk search.
Reach from current and co-reach to root after removing consumed labels.
Each remaining label must have at least one edge in this corridor.
The failed state key (current vertex, consumed label bitset) is exact.
Bounded search: UNSAT only when no cap is hit.
"""
from agent_difference_lp_audit import *
from agent_difference_integer_pilot import integer_metric,verify_lift
import subprocess,sys
src=json.load(open('agent-difference-lp-audit-6-anchor.json'));k=6;seen=set()
for v in src['survivors']:
 a=tuple(map(tuple,bounds(v,k)[0]));w=[v[(-i)%k]for i in range(k)];b=tuple(map(tuple,bounds(w,k)[0]));key=min(a,b)
 if key in seen:continue
 seen.add(key);h,V,E=exact_graph(k,v,True);root=V[((0,)*k,0,0)]
 inp=f'{k} {len(V)} {len(E)} {root}\n'+''.join(f'{V[s]} {V[t]} {l}\n'for s,t,l in E)
 for mode in [0,1]:
  r=subprocess.check_output(['/tmp/difference_reach_search',str(mode),sys.argv[1]if len(sys.argv)>1 else '300000'],input=inp,text=True);line,ans=r.splitlines();print(v,len(E),mode,line,flush=True)
  if line.startswith('FOUND'):
   W=[E[int(i)][0][1]for i in ans.split()];status,d=integer_metric(k,W)
   print('W',W,'integer metric',status,d,'verified',verify_lift(W,k,3,d)[0]if d else None,flush=True)
