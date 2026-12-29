"""Count all deletion sets satisfying necessary freed-port conditions,
without enumerating sets: OR-mask generating function grouped by identical
coverage. Each old bad pair needs its first/last new edge close enough.
"""
import collections,math,time,json,pathlib
from fixed_interface import bad_pairs
def count(n,maxk=8):
 j=json.load(open(pathlib.Path(__file__).resolve().parent.parent/f'certificates/source-nearmiss-{n}.json'));E=list(map(tuple,j['edges']));A=[set() for _ in range(n)]
 for a,b in E:A[a].add(b);A[b].add(a)
 R1=[x|{i} for i,x in enumerate(A)];R2=[set.union(*(R1[v] for v in R1[u])) for u in range(n)]
 Q=set()
 for u,v in bad_pairs(n,E):
    Q.update(map(frozenset,[R2[u],R2[v],R1[u]|{v},R1[v]|{u}]))
 Q=sorted(Q,key=lambda x:(len(x),sorted(x)));m=len(Q);allmask=(1<<m)-1
 def mask(F):return sum(1<<i for i,q in enumerate(Q) if F&q)
 initial=mask({v for v in range(n) if len(A[v])<5})
 groups=collections.Counter(mask(set(e)) for e in E)
 dp=[collections.Counter() for _ in range(maxk+1)];dp[0][initial]=1
 t=time.monotonic()
 for f,h in groups.items():
    ndp=[collections.Counter() for _ in dp]
    for k in range(maxk+1):
        for x,c in dp[k].items():
            ndp[k][x]+=c
            for j in range(1,min(h,maxk-k)+1):ndp[k+j][x|f]+=c*math.comb(h,j)
    dp=ndp
 print('n',n,'unique constraints',m,'edge classes',len(groups),'states',sum(map(len,dp)),'sec',time.monotonic()-t)
 for k,d in enumerate(dp):
    total=math.comb(len(E),k);assert sum(d.values())==total
    print(k,d[allmask],total,'frac',d[allmask]/total)
if __name__=='__main__':
 for n in (77,78):count(n)
