"""Independent cap-interval replay and explicit automorphism check for entire natural small-face atlas."""
import json,time,sys,subprocess
from collections import Counter
from verify_atom_intervals import check
from small_face_atoms import face_walks
from atom_library import cyclic4

def canon(E):return tuple(sorted(tuple(sorted(e)) for e in E))
if __name__=='__main__':
    p='prism-hamilton/notes/small-face-atoms.json';rows=json.load(open(p));S=Counter();start=time.monotonic();cert=[]
    for a in rows:
        G=a['edges'];E=set(canon(G));n=1+max(max(e) for e in G);aut=a['automorphisms'];capset=set();rs=[]
        assert all(len(c)<=5 for c in a['faces']) and len(a['faces'])==n//2+2
        for m in aut:
            assert sorted(m)==list(range(n)) and set(canon((m[u],m[v]) for u,v in E))==E
        for cap in a['caps']:
            v=cap['outer'];o=set(cap['orbit']);assert o<={m[v] for m in aut} and not o&capset;capset|=o
            z,x=check(dict(atom=f'small-face-{n}',edges=G,**cap));S.update(z);S['cap_orbits']+=1;rs.append(dict(**x,orbit=cap['orbit']))
        assert capset==set(range(n));S['atoms']+=1;S['all_caps']+=n;cert.append(dict(edges=G,faces=a['faces'],automorphisms=aut,caps=rs))
    all_expected=[]
    for n in (8,10,12,14,16,18,20):
        p=subprocess.check_output(['/tmp/plantri58','-d','-a','-m4',str(n//2+2)],stderr=subprocess.DEVNULL)
        for line in p.splitlines():
            _,t=line.split(b' ',1);A=[list(v-97 for v in s) for s in t.split(b',')]
            if max(map(len,face_walks(A)))>5:continue
            G=[(u,v) for u,a in enumerate(A) for v in a if u<v]
            if cyclic4(G):all_expected.append(canon(G))
    assert sorted(all_expected)==sorted(canon(a['edges']) for a in rows)
    print('atlas complete and checked',S,'elapsed',time.monotonic()-start,flush=True)
    json.dump(cert,open('prism-hamilton/notes/small-face-atoms-compact.json','w'))
