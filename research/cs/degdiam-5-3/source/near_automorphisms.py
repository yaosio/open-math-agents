"""Enumerate and verify all graph automorphisms by paired color refinement.
No cap needed for these inputs; only witnessed permutations used for symmetry."""
import json,pathlib,collections,time
def run(n):
 E=set(map(tuple,json.load(open(pathlib.Path(__file__).resolve().parent.parent/f'certificates/source-nearmiss-{n}.json'))['edges']))
 A=[set() for _ in range(n)]
 for a,b in E:A[a].add(b);A[b].add(a)
 def sig(u):
    seen={u};cnt=[]
    for _ in range(3):seen|=set.union(*(A[v] for v in seen));cnt.append(len(seen))
    return tuple(cnt)
 ts={s:i for i,s in enumerate(sorted(set(map(sig,range(n)))))}
 init=[ts[sig(u)] for u in range(n)]
 def refine(c,d):
    while True:
        sig=[(c[i],tuple(sorted(c[j] for j in A[i]))) for i in range(n)]
        tig=[(d[i],tuple(sorted(d[j] for j in A[i]))) for i in range(n)]
        T={x:i for i,x in enumerate(sorted(set(sig+tig)))}
        a=[T[x] for x in sig];b=[T[x] for x in tig]
        if collections.Counter(a)!=collections.Counter(b):return None
        if len(set(a))==len(set(c)):return a,b
        c,d=a,b
 P=[];nodes=0;t=time.monotonic()
 def rec(c,d):
    nonlocal nodes
    nodes+=1
    r=refine(c,d)
    if r is None:return
    c,d=r;C=collections.defaultdict(list);D=collections.defaultdict(list)
    for i,x in enumerate(c):C[x].append(i)
    for i,x in enumerate(d):D[x].append(i)
    if len(C)==n:
        p=[D[x][0] for x in c]
        assert sorted(p)==list(range(n)) and {tuple(sorted((p[a],p[b]))) for a,b in E}==E
        P.append(p);return
    k=min((x for x in C if len(C[x])>1),key=lambda x:len(C[x]))
    u=C[k][0];lab=max(c)+1
    for v in D[k]:
        a=c[:];b=d[:];a[u]=b[v]=lab;rec(a,b)
 rec(init,init)
 print(n,'autos',len(P),'nodes',nodes,'sec',time.monotonic()-t)
 # archive edge permutations (and vertex permutations) for exact replay.
 edges=sorted(E);idx={e:i for i,e in enumerate(edges)}
 M=[[idx[tuple(sorted((p[a],p[b])))] for a,b in edges] for p in P]
 orb=[min(p[i] for p in M) for i in range(len(edges))]
 print('edge orbits',len(set(orb)),collections.Counter(orb).most_common(8))
 json.dump({'vertices':P,'edges':edges,'edge_permutations':M,'edge_orbits':orb},open(pathlib.Path(__file__).resolve().parent.parent/f'certificates/near{n}-autos.json','w'))
 with open(f'/tmp/dd-near{n}-autos.txt','w') as f:
    f.write(f'{len(M)} {len(edges)}\n');f.write('\n'.join(' '.join(map(str,p)) for p in M)+'\n')
if __name__=='__main__':
 for n in [77,78]:run(n)
