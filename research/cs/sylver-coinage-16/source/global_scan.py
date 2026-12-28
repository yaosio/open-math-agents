"""Cross-position memoized witness search. Terms already evaluated by the
prior bounded Kunz sweep are skipped rather than repeated. Test only
exceptional non-symmetric odd children; prioritize small finite genus."""
from ender_solver import *
from prune40 import genus
from pathlib import Path
prior=json.load(open('sylver/notes/short_scan.json'))
P={i['reply'] for i in prior if i['witnesses']}
existing={i['reply']:{int(x[0]) for x in i['results']} for i in prior}
data=json.load(open('sylver/notes/prune40.json'))
tests=[]
for x in data['candidates']:
    r=x['reply']
    if r in P:continue
    for n in [n for n in x['nonender_odd'] if n not in existing.get(r,set())][:4]:
        G=minimal(tuple(x['generators'])+(n,))
        tests.append((genus(G),r,n,G))
tests.sort()
solver=Solver('cache_first',3000000)
total_budget=1400000;per_budget=75000
results=[];start=monotonic()
for g,r,n,G in tests:
    if r in P:continue
    if len(solver.memo)>=total_budget or monotonic()-start>=95:break
    before=len(solver.memo);solver.cap=min(total_budget,before+per_budget)
    try:v=solver.solve(gaps_mask(G))
    except Limit:v=None
    if v==0:P.add(r)
    results.append({'r':r,'n':n,'G':G,'genus':g,'v':v,'new_states':len(solver.memo)-before})
    if v==0 or len(results)%10==0:print('test',len(results),'r',r,'n',n,'outcome',v,'new',len(solver.memo)-before,'total',len(solver.memo),flush=True)
    Path('sylver/notes/global_scan.json').write_text(json.dumps(results,indent=2))
print('done',len(results),'total states',len(solver.memo),'new P witnesses',[(a['r'],a['n'],a['G']) for a in results if a['v']==0],'elapsed',monotonic()-start,flush=True)
# Replays of any found P witness are independent of global table.
print('exact memo',solver.verify(),flush=True)
