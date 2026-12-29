from mixed_core import graph
from tight_family import near_tight
from collections import Counter
import subprocess,time,json,sys

def triangle_free(n):
    p=subprocess.Popen(['/tmp/plantri58','-d','-a','-m4',str(n//2+2)],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True)
    for line in p.stdout:
        k,s=line.split();G=[(i,ord(v)-97) for i,row in enumerate(s.split(',')) for v in row if i<ord(v)-97]
        A=[set() for _ in range(n)]
        for u,v in G:A[u].add(v);A[v].add(u)
        if not any(A[u]&A[v] for u,v in G):yield G
    assert p.wait()==0
if __name__=='__main__':
    F=[];st=time.monotonic()
    for n in map(int,sys.argv[1:] or [20,22,24]):
        S=Counter();t=time.monotonic()
        for G in triangle_free(n):
            W=near_tight(G,S);S['graphs']+=1
            if W is None:S['failed']+=1;F.append((n,G))
            if S['graphs']%500==0:print(n,S,'elapsed',time.monotonic()-t,flush=True)
        print(n,'FINAL',S,'elapsed',time.monotonic()-t,flush=True)
    json.dump(F,open('prism-hamilton/notes/tight-trianglefree-failures.json','w'))
