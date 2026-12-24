"""Test Claude's two-budget necessary condition on published 15-key optimum.
No search for an optimum: replay maximum-depth paths with full original labels.
A successful witness for a key = a feasible length-27 path with key < median.
Only if all longest paths checked can absence prove the asymmetric upper bound.
"""
import sys
from pathlib import Path
sys.path.insert(0,'upstream-cremer/code/verifier')
import verify_rs_algorithm as V
path=Path(sys.argv[1] if len(sys.argv)>1 else 'upstream-sea/logs/backward/algorithms/14_6.rs')
prog=V.link(V.parse(path.read_text())); stats=V.check(prog); order=V.topological_order(prog)
n=prog.root.arity; assert n==14 and V.root_rank(prog)==6 and stats['worst_case']==25
cost={}
def cost_stmt(s): return cost[s.callee.name] if isinstance(s,V.Call) else 0
for f in reversed(order):
    b=f.body
    cost[f.name]=1+max(cost_stmt(b.then),cost_stmt(b.els)) if isinstance(b,V.If) else cost_stmt(b)
full=(1<<n)-1; covered=0; leaves=0
def rec(f,args,dual,P,depth,trace):
    global covered,leaves
    b=f.body
    def next_stmt(s,Q,dd,history):
        global covered,leaves
        if isinstance(s,V.Call):
            rec(s.callee,tuple(args[j] for j in s.args),dual^s.flip,Q,dd,history)
        else:
            assert dd==25
            answer=args[s.pos]; lo=sum(1<<j for j in range(n) if Q[j]>>answer&1)
            assert lo.bit_count()==6 and Q[answer].bit_count()==7, (answer,Q)
            leaves+=1
            new=Q[answer]&~covered
            if new:
                covered|=Q[answer]
                print('max-depth leaf',leaves,'new high keys', [j for j in range(n) if new>>j&1], 'median',answer,'trace',history,flush=True)
    if covered==full:return
    if isinstance(b,V.If):
        for yes,s in [(True,b.then),(False,b.els)]:
            if depth+1+cost_stmt(s)!=25:continue
            x,y=args[b.x],args[b.y]
            if yes==dual:x,y=y,x
            if P[y]>>x&1:continue
            Q=V.add_relation(P,x,y) if not (P[x]>>y&1) else P
            next_stmt(s,Q,depth+1,trace+[(x,y)])
            if covered==full:return
    else:next_stmt(b,P,depth,trace)
rec(prog.root,tuple(range(n)),False,[0]*n,0,[])
print('published static check passed; maximum-depth leaves visited',leaves,'keys with 25-comparison high witness',covered.bit_count(),'of',n,'uncovered',[j for j in range(n) if not covered>>j&1])
