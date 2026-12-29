"""Verify entire finite base class and cap orbit coverage."""
import json,time
from collections import Counter
from square_factor_atoms import atoms
from verify_atom_intervals import check
def canon(G):return tuple(sorted(tuple(sorted(e)) for e in G))
if __name__=='__main__':
    t=time.monotonic();rows=json.load(open('prism-hamilton/notes/square-factor-atoms.json'));out=[];S=Counter()
    assert sorted(canon(G) for G,A,f in atoms())==sorted(canon(r['edges']) for r in rows)
    for row in rows:
        G=row['edges'];n=1+max(max(e) for e in G);seen=set();res=[]
        for a in row['automorphisms']:
            assert sorted(a)==list(range(n)) and canon((a[u],a[v]) for u,v in G)==canon(G)
        for cap in row['caps']:
            v=cap['outer'];O=set(cap['orbit']);assert O<={a[v] for a in row['automorphisms']} and not O&seen;seen|=O
            st,x=check(dict(atom='square-factor',edges=G,**cap));S.update(st);res.append(dict(**x,orbit=cap['orbit']));S['cap_orbits']+=1
        assert seen==set(range(n));S['atoms']+=1;S['caps']+=n
        out.append(dict(edges=G,automorphisms=row['automorphisms'],factors=row['factors'],caps=res))
    json.dump(out,open('prism-hamilton/notes/square-factor-atoms-compact.json','w'))
    print('verified',S,'time',time.monotonic()-t)
