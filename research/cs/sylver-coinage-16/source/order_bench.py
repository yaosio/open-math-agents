from ender_solver import *
from prune40 import genus
from time import monotonic
data=json.load(open('sylver/notes/prune40.json'));G=[]
for x in data['candidates']:
 for n in x['nonender_odd'][:6]:
    g=minimal(tuple(x['generators'])+(n,))
    if genus(g)<=60:G.append(g)
G=list(dict.fromkeys(G))[:20]
print('benchmark roots',len(G),flush=True)
results=[];expected=None
for mode in ['base','cache_first','cache_small','ender_witness','comparable_witness']:
    t=monotonic();s=Solver(mode,3000000);out=[s.solve(gaps_mask(g))==0 for g in G]
    elapsed=monotonic()-t
    if expected is None:expected=out
    else:assert out==expected
    n=s.verify()
    A={'mode':mode,'roots':len(G),'states':n,'time':round(elapsed,4),'edges':s.edges,'cache_wins':s.cache_wins,'shortcuts':s.shortcuts,'paired':s.paired}
    print(A,flush=True);results.append(A)
    json.dump({'roots':G,'outcomes_p':expected,'results':results},open('sylver/notes/order_bench.json','w'),indent=2)
