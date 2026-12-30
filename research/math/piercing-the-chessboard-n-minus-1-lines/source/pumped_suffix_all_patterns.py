"""Uniform Hall-capacity verifier for nine k3 suffix obstruction families.
Finite t=0..5 cases + one normalized terminal CSP for arbitrary t>=6.
Uses direct integer pair and determinant checks, independent of the
original rational strip-fit CSP. Only proves these literal languages.
"""
import itertools,json,sys,time
from functools import lru_cache
W=6;s=5;M=(1<<5)|(1<<30)
def comparable(a,b):return (a[0]-b[0])*(a[1]-b[1])>0
@lru_cache(None)
def feasible(C):
    if any(comparable(a,b) for a,b in itertools.combinations(C,2)):return False
    for a,b,c in itertools.combinations(C,3):
        if len({a,b,c})<3:continue
        D=max(abs(p[0]-q[0])+abs(p[1]-q[1]) for p,q in itertools.combinations((a,b,c),2))
        delta=abs((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]))
        if delta>=D:return False
    return True
def csp(A,V,cap=None,maxnodes=200000):
    assert not(set(A)&set(V)),(set(A)&set(V))
    V=tuple(sorted(set(V)));G={}
    D={v:tuple(i for i,a in enumerate(A) if not comparable(a,v)) for v in V}
    cnt=0
    def dfs(P):
        nonlocal cnt
        cnt+=1
        if cnt>maxnodes:return None
        if not P:return True
        options=[]
        for p in P:
            cand=[j for j in D[p] if (cap is None or j in G or len(G)<cap) and feasible(tuple(sorted(G.get(j,[A[j]])+[p])))]
            if not cand:return False
            options.append((len(cand),p,cand))
        _,p,cand=min(options)
        Q=tuple(q for q in P if p!=q);unknown=False
        for j in cand:
            new=j not in G
            if new:G[j]=[A[j]]
            G[j].append(p);ans=dfs(Q);G[j].pop()
            if new:del G[j]
            if ans is True:return True
            if ans is None:unknown=True
        return None if unknown else False
    return dfs(V),cnt
def main(path,out):
    P=json.load(open(path));rules=[];st=time.monotonic()
    for idx,o in enumerate(P[2:],2):
        q=11;req=o['required_masks'];n=o['length']
        assert req[:11]==[1,1,1,1,8]+[M]*4+[32,16777248]
        while q<n and req[q]==M:q+=1
        d=n-q
        assert d>0
        C=set(map(tuple,o['core']))
        tail={(x-q,y-q) for x,y in C if min(x,y,n-1)>=q}
        # Check that the parameterized family's anchors and core are
        # genuinely present in every word of the proposed mask language.
        for t in range(6):
            z=11+t;L=z+d
            A=[(j,j if j<4 else 7 if j==4 else j+5) for j in range(L)]
            V={(i+5,i) for i in list(range(5,9))+list(range(11,z))}|{(14,10)}|{(x+z,y+z) for x,y in tail}
            R=req[:11]+[M]*t+req[q:]
            assert len(R)==L
            for j,(x,y) in enumerate(A):
                assert 0<=x-j<W and 0<=y-j<W and R[j]>>(W*(x-j)+y-j)&1
            for x,y in V:
                j=min(x,y,L-1)
                assert 0<=x-j<W and 0<=y-j<W and R[j]>>(W*(x-j)+y-j)&1
            result,nodes=csp(A,V)
            assert result is False,(idx,t,result,nodes)
            print('base',idx,t,nodes,flush=True)
        S=tail|{(i+5,i) for i in range(-6,0)}
        A=[(j,j+5) for j in range(-11,d)]
        # Every preceding anchor j<-11 is strictly SW of S: min(S)>=-6.
        assert min(min(v) for v in S)>=-6
        # For t>=6 earlier B chain ends at q−7, whose x=q−2<min S.x
        # and y=q−7<min S.y. Fixed P=(14,10) also SW.
        assert min(x for x,y in S)>=-1 and min(y for x,y in S)>=-6
        # All terminal points canonical ranks >= q with offsets within W.
        for x,y in tail:
            j=min(x,y,d-1)
            assert 0<=j<d and 0<=x-j<W and 0<=y-j<W
            assert req[q+j]>>(W*(x-j)+y-j)&1
        for j in range(d):
            assert req[q+j]>>5&1 # terminal anchors offsets(0,5)
        result,nodes=csp(A,S,cap=d+8)
        assert result is False,(idx,'large',result,nodes)
        print('parametric',idx,'tail length',d,'cap',d+8,'nodes',nodes,flush=True)
        rules.append({'prefix':req[:11],'loop_mask':M,'suffix':req[q:],'first_anchor':0,
                      'anchor_offset':[0,5],'tail':sorted(tail),'cap':d+8,'source_pattern':idx})
    json.dump(rules,open(out,'w'));print('PASS',len(rules),'all-repeat families seconds',round(time.monotonic()-st,3),flush=True)
if __name__=='__main__':main(sys.argv[1],sys.argv[2])
