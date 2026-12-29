"""All cyclically 4-edge-connected cubic planar atoms with all faces <=5.
Euler: 3n <=5(n/2+2) implies n<=20; use exact plantri generation and face walks.
Verified embedding-induced automorphisms reduce retained cap choices.
"""
from atom_interval_cover import all_placements
from atom_library import cyclic4
from collections import Counter
import subprocess,time,json

def face_walks(A):
    seen=set();F=[]
    for u,ne in enumerate(A):
        for v in ne:
            if (u,v) in seen:continue
            c=[];a,b=u,v
            while (a,b) not in seen:
                seen.add((a,b));c.append(a);a,b=b,A[b][(A[b].index(a)+1)%3]
            assert (a,b)==(u,v);F.append(c)
    return F

def automorphisms(A):
    n=len(A);ans=[]
    for a in range(n):
        for b in A[a]:
            for s in (1,-1):
                m={0:a,A[0][0]:b};q=[(0,A[0][0])];done=set();valid=True
                for u,v in q:
                    if u in done:continue
                    done.add(u);j=A[u].index(v);k=A[m[u]].index(m[v]);
                    for i in range(3):
                        x=A[u][(j+i)%3];y=A[m[u]][(k+s*i)%3]
                        if x in m and m[x]!=y:valid=False;break
                        m[x]=y;q.append((x,u))
                    if not valid:break
                if valid and len(m)==n and len(set(m.values()))==n and all(m[v] in A[m[u]] for u in range(n) for v in A[u]):ans.append(tuple(m[u] for u in range(n)))
    return sorted(set(ans))

def orbits(A):
    aut=automorphisms(A);todo=set(range(len(A)));out=[]
    while todo:
        v=min(todo);inds={p[v] for p in aut};assert v in inds;out.append((v,sorted(inds)));todo-=inds
    return out,aut
if __name__=='__main__':
    st=time.monotonic();atlas=[];S=Counter()
    for n in (8,10,12,14,16,18,20):
        p=subprocess.check_output(['/tmp/plantri58','-d','-a','-m4',str(n//2+2)],stderr=subprocess.DEVNULL)
        for line in p.splitlines():
            _,t=line.split(b' ',1);A=[list(v-97 for v in s) for s in t.split(b',')];F=face_walks(A);assert len(F)==n//2+2
            if max(map(len,F))>5:continue
            G=[(u,v) for u,a in enumerate(A) for v in a if u<v]
            if not cyclic4(G):continue
            reps,aut=orbits(A);row=dict(edges=G,faces=F,automorphisms=aut,caps=[]);S['atoms']+=1
            for v,orb in reps:
                cert,bad=all_placements(G,v,S,time.monotonic()+25)
                row['caps'].append(dict(outer=v,orbit=orb,cert=cert,bad=bad));S['cap_orbits']+=1
                if bad is not None:S['failed_caps']+=1;print('FAIL OR TIMEOUT',n,v,{k:w for k,w in bad.items() if k not in ['partial','responses']},flush=True)
            atlas.append(row);print(n,'cap orbit sizes',[len(s) for _,s in reps],S,'sec',time.monotonic()-st,flush=True)
    json.dump(atlas,open('prism-hamilton/notes/small-face-atoms.json','w'))
