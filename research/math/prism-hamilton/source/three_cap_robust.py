"""K4 atom with retained outer cap and two or three child caps.

Replay: python prism-hamilton/source/three_cap_robust.py
Optional JSON path argument writes explicit response witnesses. Each child
may independently omit one of the three majority matchings in each of the
three unordered distinct exit classes. No equal exits are required.
"""
import itertools as it
import json
from collections import defaultdict
from two_cap_robust import get_signatures, normalize, match, ports, glue

ts = list(it.combinations(range(3),2))


def opts(sig,j):
    off = 6*j
    ri = sorted(x-off for x in ports(sig[0]) & set(range(off,off+6)))
    if len(ri) not in (2,4):
        return []
    c = 0 if len(ri)==2 else 1
    mi = ri if c==0 else sorted(set(range(6))-set(ri))
    if not mi[0]<3<=mi[1] or mi[0]==mi[1]-3:
        return []
    a,b = mi[0],mi[1]-3
    flip = a>b
    t = ts.index(tuple(sorted((a,b))))
    def sw(x):
        return (x+3)%6 if flip else x
    majports = sorted(set(range(6))-set(map(sw,mi)))
    out = []
    for p,m in enumerate(match(majports)):
        child = [None,None]
        child[c] = normalize([(off+mi[0],off+mi[1])])
        child[1-c] = normalize((off+sw(x),off+sw(y)) for x,y in m)
        out.append((t,p,child))
    return out


def check(k):
    G = list(it.combinations(range(4),2))
    caps = list(range(k+1))
    S,nodes,adj,E = get_signatures(G,*caps)
    R = defaultdict(dict)
    for sig,mask in S.items():
        ro = sorted(ports(sig[0]) & set(range(6)))
        if len(ro)!=2 or not (ro[0]<3<=ro[1]) or ro[0]>=ro[1]-3:
            continue
        e = (ro[0],ro[1]-3)
        qs = list(match(sorted(set(range(6))-set(ro))))
        for chs in it.product(*(opts(sig,j) for j in range(1,k+1))):
            Q = [glue(sig[c],sum((x[2][c] for x in chs),())) for c in (0,1)]
            if None not in Q and Q[0]==(tuple(ro),):
                key = (qs.index(Q[1]),tuple((t,p) for t,p,_ in chs))
                R[e].setdefault(key,dict(mask=mask,parent=sig,children=[x[2] for x in chs],output=Q))
    choices = list(it.product(range(3),repeat=3))
    print('K4',k,'children:',len(S),'signatures,',nodes,'nodes')
    rows = []
    for e in ts:
        for Ms in it.product(choices,repeat=k):
            qset = {q for q,tp in R[e] if all(m[t]!=p for m,(t,p) in zip(Ms,tp))}
            assert len(qset)>=2,(e,Ms,qset)
        print('exit',e,'responses',len(R[e]),'all',len(choices)**k,'child choices PASS')
        rows.append(dict(outer_exit=e,responses=[dict(q=q,tp=tp,**w) for (q,tp),w in R[e].items()]))
    return dict(children=k,edges=G,caps=caps,neighbors=adj,prism_fragment_edges=E,
                signatures=len(S),nodes=nodes,rows=rows)


if __name__=='__main__':
    rows = [check(2),check(3)]
    import sys
    if len(sys.argv)>1:
        with open(sys.argv[1],'w') as f:
            json.dump(rows,f,indent=2)
