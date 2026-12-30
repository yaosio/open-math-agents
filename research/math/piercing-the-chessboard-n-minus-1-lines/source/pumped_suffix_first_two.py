"""Uniform suffix capacity verifier for learned patterns 0 and 1.
Uses exact integer CSP from pumped_suffix_all_patterns.py."""
import json,sys
from pumped_suffix_all_patterns import csp,W,s,M
def main(path,out):
    P=json.load(open(path));Q=[]
    for idx,o in enumerate(P[:2]):
        req=o['required_masks'];n=o['length'];q=5
        assert req[:5]==[1,1,1,1,8]
        while q<n and req[q]==M:q+=1
        assert q==9
        d=n-q;tail={(x-q,y-q) for x,y in map(tuple,o['core']) if min(x,y,n-1)>=q}
        # Partition off the early strictly increasing B-chain. For pattern
        # zero retain its last single B in S to ensure strict comparability;
        # for pattern one no B need remain in S.
        for t in range(7):
            z=5+t;L=z+d;h=min(t,1) if idx==0 else 0
            # suffix normalized to z, subtracting anchors consumed earlier
            S=tail|{(i+5,i) for i in range(-h,0)}
            A=[(j-z,(j if j<4 else 7 if j==4 else j+5)-z) for j in range(max(4,z-h-5),L)]
            # Earlier excluded anchor ranks 4..z-h-6 are strictly SW.
            # All points are strictly above anchors0..3; earlier B points
            # i=5..z-h-1 are strictly comparable to every S point.
            assert all(min(x+z,y+z)>3 for x,y in S)
            assert not t-h or all(x>4-h and y> -h-1 for x,y in S)
            R=req[:5]+[M]*t+req[q:]
            for x,y in S:
                x+=z;y+=z;r=min(x,y,L-1)
                assert 0<=x-r<W and 0<=y-r<W and R[r]>>(W*(x-r)+y-r)&1
            result,nodes=csp(A,S,cap=h+d+1)
            assert result is False,(idx,t,result,nodes)
            print('first',idx,t,'cap',h+d+1,'nodes',nodes,flush=True)
        # t>=6: h fixed, earliest retained anchor j=max(4,z-h-5)
        # is >=5 for both; all normalized anchors standard; S unchanged.
        Q.append({'prefix':req[:5],'loop_mask':M,'suffix':req[q:],'first_anchor':0,'anchor_offset':[0,5],'tail':sorted(tail),'source_pattern':idx})
    json.dump(Q,open(out,'w'));print('PASS first two parametric families',flush=True)
if __name__=='__main__':main(sys.argv[1],sys.argv[2])
