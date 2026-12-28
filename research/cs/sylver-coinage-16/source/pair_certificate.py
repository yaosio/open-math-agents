"""P-only proof DAG. Symmetric two-move witnesses cover BOTH orders.
For an N child with a comparable safe move, the checked theorem replaces
the child proof. No N-state table is retained."""
from ender_solver import *
from pathlib import Path

def extract(s,roots):
    cert={}
    def visit(G):
        if G in cert:return
        assert s.memo.get(G)==0
        todo=set(moves(G));pairs=[];theorem=[];choices={}
        for m in todo:
            C=add(G,m);r=s.memo.get(C)
            if r is not None and r>0:
                choices[m]=r;choices.setdefault(r,m)
        # First cover direct reciprocal pair witnesses if possible; prefer
        # cheap theorem children when available to avoid any descendants.
        for m in sorted(todo):
            C=add(G,m);v=ender_oracle(C,True)
            if v is not None and v<0:
                theorem.append((m,-v))
        todo-={m for m,t in theorem}
        for m in sorted(todo.copy()):
            if m not in todo:continue
            r=choices[m]
            H=add(G,m)
            assert H>>r&1 and add(G,r)>>m&1
            P=add(H,r)
            assert P==add(add(G,r),m) and s.memo.get(P)==0
            pairs.append((m,r));todo.discard(m);todo.discard(r)
            visit(P)
        assert not todo
        cert[G]=(theorem,pairs)
    for G in roots:visit(G)
    return cert

def run(path):
    sets=[(11,16,26,40),(16,19,26,40),(11,16,40,50)]
    s=Solver('cache_first',2000000);roots=[gaps_mask(minimal(g)) for g in sets]
    assert all(s.solve(g)==0 for g in roots)
    proof=extract(s,roots)
    rows=sorted(proof.items(),key=lambda x:(x[0].bit_count(),x[0]))
    with open(path,'w') as f:json.dump({'roots':[{'generators':G,'mask':hex(g)} for G,g in zip(sets,roots)],'rows':[[hex(g),t,p] for g,(t,p) in rows]},f,separators=(',',':'))
    print('searched',len(s.memo),'P-only certificate nodes',len(proof),'two-move pairs',sum(len(p) for t,p in proof.values()),'comparable shortcuts',sum(len(t) for t,p in proof.values()),'bytes',Path(path).stat().st_size)
if __name__=='__main__':run(sys.argv[1])
