"""Complete base cases for fixed-square-pair robustness: cyclic4 atoms with
a spanning disjoint square factor and at most four squares."""
from small_face_atoms import orbits
from atom_library import cyclic4
from mixed_core import even_cycles
from atom_interval_cover import all_placements
from collections import Counter
import subprocess,time,json

def square_factors(G):
    n=1+max(max(e) for e in G);C=[(b,c) for b,c in even_cycles(G,4) if len(c)==4]
    def rec(mask):
        if not mask:yield ();return
        v=mask&-mask
        for b,c in C:
            if b&v and b&mask==b:
                for X in rec(mask^b):yield (c,)+X
    yield from rec((1<<n)-1)

def atoms():
    for n in (8,12,16):
        for line in subprocess.check_output(['/tmp/plantri58','-d','-a','-m4',str(n//2+2)],stderr=subprocess.DEVNULL).splitlines():
            _,t=line.split(b' ',1);A=[list(v-97 for v in s) for s in t.split(b',')]
            G=[(u,v) for u,a in enumerate(A) for v in a if u<v]
            f=list(square_factors(G))
            if f and cyclic4(G):yield G,A,f

if __name__=='__main__':
    S=Counter();t=time.monotonic();rows=[]
    for G,A,f in atoms():
        O,aut=orbits(A);caps=[]
        for v,o in O:
            cert,bad=all_placements(G,v,S,time.monotonic()+30);assert bad is None,(len(A),v,bad)
            caps.append(dict(outer=v,orbit=o,cert=cert,bad=None))
        rows.append(dict(edges=G,factors=f,automorphisms=aut,caps=caps))
        print(len(A),'factor count',len(f),'cap orbits',len(O),S,'sec',time.monotonic()-t,flush=True)
    json.dump(rows,open('prism-hamilton/notes/square-factor-atoms.json','w'))
