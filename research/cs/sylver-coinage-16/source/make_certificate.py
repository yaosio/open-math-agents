"""Extract only the proof-relevant finite game DAG, not the search memo."""
from ender_solver import *
from pathlib import Path
def extract(s,roots):
    cert={}
    def visit(G,v=None):
        if G in cert:
            if v is not None:assert (cert[G]==0)==(v==0)
            return
        if v is None:v=s.memo[G]
        assert v>=0
        cert[G]=v
        if v:
            assert G>>v&1 and v>1
            C=add(G,v);assert s.memo[C]==0
            visit(C,0)
        else:
            paired={}
            for m in moves(G):
                C=add(G,m)
                if C in s.memo:
                    r=s.memo[C];assert r>0
                    paired[r]=m
            for m in moves(G):
                H=add(G,m)
                r=s.memo.get(H,paired.get(m))
                assert r is not None and r>0
                visit(H,r)
    for G in roots:visit(G)
    return cert
def run(path):
    sets=[(11,16,26,40),(16,19,26,40),(11,16,40,50)]
    s=Solver('cache_first',2000000);roots=[gaps_mask(minimal(g)) for g in sets]
    assert all(s.solve(g)==0 for g in roots);s.verify()
    proof=extract(s,roots)
    # Each row [hex mask, 0 if P else winning move]. A child has fewer gaps.
    rows=sorted(proof.items(),key=lambda x:(x[0].bit_count(),x[0]))
    with open(path,'w') as f:json.dump({'roots':[{'generators':G,'mask':hex(g)} for G,g in zip(sets,roots)],'rows':[[hex(g),v] for g,v in rows]},f,separators=(',',':'))
    print('searched',len(s.memo),'certificate nodes',len(proof),'P nodes',sum(v==0 for v in proof.values()),'size',Path(path).stat().st_size)
if __name__=='__main__':run(sys.argv[1])
