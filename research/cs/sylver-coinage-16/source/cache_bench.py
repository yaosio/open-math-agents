from ender_solver import *
from prune40 import genus
from time import monotonic
data=json.load(open('sylver/notes/prune40.json'))
G=[]
for x in data['candidates']:
 for n in x['nonender_odd'][:6]:
    g=minimal(tuple(x['generators'])+(n,))
    if genus(g)<=60:G.append(g)
G=list(dict.fromkeys(G))[:20]
print('benchmark roots',len(G),flush=True)
start=monotonic();out=[];count=0;times=0
for g in G:
 s=Solver('base',1000000);v=s.solve(gaps_mask(g));out.append(v==0);count+=len(s.memo)
print('separate exact states',count,'time',monotonic()-start,flush=True)
start=monotonic();s=Solver('base',3000000);v=[s.solve(gaps_mask(g))==0 for g in G]
assert v==out
elapsed=monotonic()-start
print('shared exact states',len(s.memo),'time',elapsed,'identical',v==out,flush=True)
print('verified',s.verify(),flush=True)
json.dump({'roots':G,'outcomes_p':out,'separate_states':count,'shared_states':len(s.memo),'shared_seconds':elapsed},open('sylver/notes/cache_bench.json','w'),indent=2)
