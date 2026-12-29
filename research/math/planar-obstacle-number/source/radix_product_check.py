"""Exact arithmetic checker for the dominant-prefix/radix criterion.
Verifies a finite diagnostic, not the general geometric theorem.
Rational multiplicative factors are chosen with unique prime denominators.
"""
from fractions import Fraction as F
from itertools import product,combinations
from functools import lru_cache
import argparse,random,time
def make_tree(d,h):
    nodes=[(0,None,0)]
    for k in range(h):
        for i,(lev,par,j) in list(enumerate(nodes)):
            if lev==k:
                for j in range(1,d+1):nodes.append((k+1,i,j))
    return nodes
def main():
    pa=argparse.ArgumentParser();pa.add_argument('--degree',type=int,default=3);pa.add_argument('--depth',type=int,default=2);pa.add_argument('--paths',type=int,nargs='*',default=[3]);pa.add_argument('--ancestor',type=int,default=1)
    args=pa.parse_args();d,h,N,b=args.degree,args.depth,args.paths,args.ancestor
    if len(N)>2:raise SystemExit("diagnostic supports two paths")
    tree=make_tree(d,h);q=2
    while q<=d:q*=2
    # r=(prime+1)/prime; prime denominators occur in neither other r's numerator nor q.
    rs=[F(1000004,1000003),F(1000034,1000033)][:len(N)]
    assert all(all(r.denominator not in [z.numerator,z.denominator] and z.numerator%r.denominator!=0 for z in rs if z!=r) for r in rs)
    def scale(p):
        z=F(1)
        for r,k in zip(rs,p):z*=r**k
        return z
    assert scale(N)<1+F(1,2*q**b)
    pts=list(product(range(len(tree)),product(*(range(n+1) for n in N))))
    # product consumes generator as pool; horizontal and ancestor criteria use tree/path labels.
    S=[]
    for lev,parent,j in tree:S.append(0 if parent is None else q*S[parent]+j)
    ds=list(product((-1,0,1),repeat=len(N)))
    factors={delta:scale(delta) for delta in ds}
    prefix=[q**tree[x][0]*scale(p) for x,p in pts];suf=[S[x]*scale(p) for x,p in pts]
    # Only finite multipliers; strong separation chosen once over all pair differences.
    multipliers={q**k*z for k in range(1,b+1) for z in factors.values()}
    M=q**b*max(factors.values(),default=F(1))
    suf_bound=(1+M)*max(suf,default=F(0))+q**b+2
    gaps=[]
    for Q in multipliers:
        # sorted prefix exact comparison via bisect (nearest values give smallest nonzero gap)
        import bisect
        ordered=sorted(set(prefix))
        for a in ordered:
            z=Q*a
            j=bisect.bisect_left(ordered,z)
            for k in (j-1,j,j+1):
                if 0<=k<len(ordered) and ordered[k]!=z:gaps.append(abs(ordered[k]-z))
    R=int(suf_bound/min(gaps,default=F(1)))+1
    code=[R*x+y for x,y in zip(prefix,suf)]
    assert len(set(code))==len(code)
    def actual_ancestor(x,y,k):
        for _ in range(k):
            y=tree[y][1]
            if y is None:return False
        return y==x
    tests=good=0;start=time.monotonic()
    for i,(x,p) in enumerate(pts):
        for j,(y,z) in enumerate(pts):
            if i==j:continue
            # The finite residues fix direction and displacement in the actual label construction.
            k=(tree[y][0]-tree[x][0])%(2*b+1)
            if k>b:continue
            delta=tuple((v-u+1)%3-1 for u,v in zip(p,z))
            wantshift=all(v-u==s for u,v,s in zip(p,z,delta))
            if k==0:
                ok=code[j]==factors[delta]*code[i]
                need=(x==y and wantshift)
            else:
                Q=q**k*factors[delta]
                diff=code[j]-Q*code[i]
                ok=F(1,2)<diff<q**k-F(1,2)
                need=actual_ancestor(x,y,k) and wantshift
            assert ok==need,(x,p,y,z,k,delta,ok,need)
            tests+=1;good+=ok
    print(f"PASS tree_nodes={len(tree)} paths={N} vertices={len(pts)} b={b} q={q} R_digits={len(str(R))} exact_tests={tests} valid_pairs={good} seconds={time.monotonic()-start:.3f}")
if __name__=='__main__':main()
