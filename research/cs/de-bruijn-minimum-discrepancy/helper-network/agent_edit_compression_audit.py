"""Independent randomized direct check of the skeleton transport proof.
Not a substitute for its universal argument in the accompanying note.
"""
from random import Random
from collections import defaultdict
from bisect import bisect_right

def rel(w):
    S=set();R=set()
    for x in w:
        R.update((a,x)for a in S);S.add(x)
    return S,R

def compress(w,k,d,R,source_preserve=False):
    by=[[]for _ in range(k)]
    for i,a in enumerate(w):by[a].append(i)
    marks=set(i for P in by for i in P[:d+1]+P[-(d+1):])
    M=sorted(marks);gaps=[]
    for x,y in zip([-1]+M,M+[len(w)]):
        P=list(range(x+1,y))
        if source_preserve:
            keep=set();front={x}
            for _ in range(d):
                nextset=set()
                for j in front:
                    for a in range(k):
                        z=bisect_right(by[a],j)
                        if z<len(by[a])and by[a][z]<y:nextset.add(by[a][z])
                keep|=nextset;front=nextset
            V=sorted(keep)
        else:V=sorted(R.sample(P,min(d,len(P))))
        gaps.append((x,y,V))
    I=sorted(marks|{i for x,y,V in gaps for i in V})
    return marks,gaps,I

def transport(w,ed,marks,gaps,I,source_preserve=False):
    E={i:a for i,a in ed.items()if i in marks}
    for x,y,V in gaps:
        P=sorted((i,a)for i,a in ed.items()if x<i<y)
        if source_preserve:
            pointer=0;C=[]
            for i,a in P:
                while pointer<len(V)and w[V[pointer]]!=w[i]:pointer+=1
                assert pointer<len(V)
                C.append(V[pointer]);pointer+=1
        else:C=V[:len(P)]
        assert len(C)==len(P)
        E.update((j,a)for j,(i,a)in zip(C,P))
    assert len(E)==len(ed)
    assert all(i in I for i in E)
    return E

def random_edits(w,I,k,d,R):
    ed={}
    for i in R.sample(I,min(d,len(I))):
        a=R.randrange(k-1);ed[i]=a+(a>=w[i])
    return ed

def test(trials=5000):
    R=Random(99);reduced=0
    for _ in range(trials):
        k=R.randrange(2,7);d=R.randrange(5);n=R.randrange(75)
        w=[R.randrange(k)for _ in range(n)]
        ed=random_edits(w,list(range(n)),k,d,R)
        original=[ed.get(i,a)for i,a in enumerate(w)]
        for exact in (False,True):
            M,G,I=compress(w,k,d,R,exact)
            E=transport(w,ed,M,G,I,exact)
            compressed=[E.get(i,w[i])for i in I]
            assert rel(original)==rel(compressed)
            if exact:
                assert sum(a-w[i]for i,a in ed.items())==sum(a-w[i]for i,a in E.items())
                assert all(w[i]!=a for i,a in E.items())
            else:
                assert len(I)<=2*k*(d+1)**2+d
                reduced+=len(I)<n
            rev=random_edits(w,I,k,d,R)
            full2=[rev.get(i,a)for i,a in enumerate(w)]
            part2=[rev.get(i,w[i])for i in I]
            assert rel(full2)==rel(part2)
    print('PASS',trials,'random trials, both directions, both gap representatives; basic compression strict on',reduced)
if __name__=='__main__':test()
