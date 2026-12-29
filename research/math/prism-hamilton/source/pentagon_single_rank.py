"""Bounded test of the structural single-cycle rank criterion at valid pentagon smoothings.
Search only cycles containing the joined edge and avoiding cap x.
All successful results independently reconstruct; a timeout is inconclusive.
"""
from pentagon_smoothing_core import pentagons,smooth
from single_cycle_rank import solve
from collections import Counter
import subprocess,time,sys,json

def one(G,x,a,b,deadline,stats):
    n=1+max(max(e) for e in G);A=[[] for i in range(n)]
    for u,v in G:A[u].append(v);A[v].append(u)
    # Prefer long cycles: DFS greedily continues before trying closure.
    def rec(path,S):
        if time.monotonic()>deadline:return None
        u=path[-1]
        for v in A[u]:
            if v==a or S>>v&1:continue
            z=rec(path+[v],S|1<<v)
            if z:return z
        if a in A[u] and len(path)%2==0 and len(path)>=n//2:
            stats['cycles']+=1;W=solve(G,tuple(path))
            if W:return (tuple(path),W)
        return None
    return rec([a,b],(1<<a)|(1<<b)|(1<<x))
if __name__=='__main__':
    t=time.monotonic();S=Counter();rows=[]
    for n in map(int,sys.argv[1:] or ['20','24','26','28','30','32']):
        for line in subprocess.check_output(['/tmp/plantri58','-d','-a','-m5',str(n//2+2)],stderr=subprocess.DEVNULL).splitlines():
            _,s=line.split(b' ',1);G=[(i,v-97) for i,row in enumerate(s.split(b',')) for v in row if i<v-97];S['graphs']+=1
            for Q in pentagons(G):
                S['faces']+=1;w=None
                for j in range(5):
                    X=smooth(G,Q,j)
                    if X is None:continue
                    w=one(*X,time.monotonic()+.15,S)
                    if w:break
                if w:S['found']+=1;rows.append(dict(G=G,Q=Q,j=j,witness=w))
                else:S['unresolved']+=1
        print(n,S,'sec',time.monotonic()-t,flush=True)
    json.dump(rows,open('prism-hamilton/notes/pentagon-single-rank.json','w'))
