"""Independent P-only proof verifier; direct coin-sum and all-multiples
closure, with exact two-move commutativity and comparable-move theorem."""
import sys,json,time
from verify_certificate import root_gaps,legal_moves,direct_child

def verify(path):
    start=time.monotonic();C=json.load(open(path));P=set();pt=tt=0
    for h,theorem,pairs in C['rows']:
        G=int(h,16);assert G not in P and not G&1 and G&2
        safe=set(legal_moves(G));covered=set()
        for m,t in theorem:
            assert m in safe
            H=direct_child(G,m);assert t in legal_moves(H)
            HH=direct_child(H,t)
            for u in legal_moves(HH):
                assert direct_child(H,u)>>t&1 == 0
            covered.add(m);tt+=1
        for m,r in pairs:
            assert m in safe and r in safe
            H=direct_child(G,m);K=direct_child(G,r)
            assert r in legal_moves(H) and m in legal_moves(K)
            L=direct_child(H,r)
            assert L==direct_child(K,m) and L in P
            covered.update((m,r));pt+=1
        assert covered==safe
        P.add(G)
    for R in C['roots']:
        G=root_gaps(R['generators']);assert G==int(R['mask'],16) and G in P
        print('P independently verified:',R['generators'],'F=',G.bit_length()-1)
    print('Verified',len(P),'P nodes,',pt,'two-move pairs,',tt,'theorem children,',round(time.monotonic()-start,3),'s')
if __name__=='__main__':verify(sys.argv[1])
