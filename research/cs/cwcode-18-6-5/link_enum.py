#!/usr/bin/env python3
"""Enumerate all completions of the central degree-20 link in each canonical star.
Link blocks contain x, so their other four points must pairwise intersect in <=1.
Weighted group structure cut thousands of words to <=225 link vertices.
Exact bitset clique enumeration, greedy coloring bound (safe upper bound).
"""
import itertools,collections,json,time,sys,os
from canonical_star import cases, X

def enum(idx,kind,rs,z,fixed,limit=0):
    target=20-sum(bool(b&X) for b in fixed)
    vs=[]
    for s in itertools.combinations([i for i in range(18) if i not in (16,17,z)],4):
        b=X|sum(1<<i for i in s)
        if all((b&t).bit_count()<=2 for t in fixed):vs.append(b)
    adj=[sum(1<<j for j,w in enumerate(vs) if j!=i and (v&w).bit_count()<=2) for i,v in enumerate(vs)]
    count=0;nodes=0;t0=time.monotonic();path=[];timed=False
    out=open(f'link-completions-{idx}.jsonl','w')
    def coloring(P):
        order=[];bnd=[];k=0
        while P:
            k+=1;Q=P
            while Q:
                v=(Q&-Q).bit_length()-1;Q&=~(1<<v);P&=~(1<<v);Q&=~adj[v];order.append(v);bnd.append(k)
        return order,bnd
    def dfs(P):
        nonlocal count,nodes,timed
        nodes+=1
        if nodes%4096==0 and limit and time.monotonic()-t0>limit:timed=True;return
        if len(path)==target:
            b=sorted(fixed+[vs[i] for i in path]);assert len(b)==20 and all((x&y).bit_count()<=2 for x,y in itertools.combinations(b,2));out.write(json.dumps(b)+'\n');count+=1;return
        if P.bit_count()+len(path)<target:return
        o,bd=coloring(P)
        for v,b in zip(reversed(o),reversed(bd)):
            if b+len(path)<target or timed:return
            path.append(v);dfs(P&adj[v]);path.pop();P&=~(1<<v)
    dfs((1<<len(vs))-1);out.close();print(json.dumps(dict(case=idx,kind=kind,candidates=len(vs),target=target,completions=count,nodes=nodes,timed_out=timed,sec=time.monotonic()-t0)),flush=True)

if __name__=='__main__':
    for i,(kind,rs,(z,fixed)) in enumerate(cases()):enum(i,kind,rs,z,fixed,float(sys.argv[1]) if len(sys.argv)>1 else 30)
