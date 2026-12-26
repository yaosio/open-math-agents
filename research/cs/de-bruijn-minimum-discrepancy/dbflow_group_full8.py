"""All n=3 boxes invariant under two 3-cycles and two fixed letters.
Rank with packed bitset intersections; quotient by group normalizer.
This explores a restricted symmetry family of k=8, not all boxes."""
import itertools,sys,time,json,numpy as np
from dbflow_group_boxes import all_boxes
from dbflow_symmetry import solve
k=8;n=3;g=[0,1,3,4,2,6,7,5];m=k-1
P=list(itertools.combinations(range(m),2))
# normalizer: rotate independently, optionally swap cycles, simultaneously invert
perms=[]
for sw,z,a,b in itertools.product(range(2),(1,2),range(3),range(3)):
    u=[0]
    groups=[[1,2,3],[4,5,6]]
    for i,rot in enumerate((a,b)):
        group=groups[i^sw];u.extend(group[(z*j+rot)%3]for j in range(3))
    perms.append(u)
def cod(T):return sum(int(T[a,b])<<(2*i)for i,(a,b)in enumerate(P))
seen=set();cases=[]
st=time.perf_counter()
for vals,T in all_boxes(k,n,g):
    c=min(cod(T[np.ix_(p,p)])for p in perms)
    if c not in seen:seen.add(c);cases.append((c,T))
print('valid normalized classes',len(cases),'time',round(time.perf_counter()-st,3),flush=True)
X=np.array(list(itertools.product(range(4),repeat=m)),dtype=np.int8)
masks=[]
for a,b in P:
    d=X[:,a]-X[:,b]
    masks.append([int.from_bytes(np.packbits((d>=-t)&(d<=n-t),bitorder='little').tobytes(),'little')for t in range(4)])
full=(1<<len(X))-1
def rank(T):
    v=full
    for j,(a,b)in enumerate(P):v&=masks[j][int(T[a,b])]
    return v.bit_count()
R=sorted(((rank(T),c,T)for c,T in cases),key=lambda x:x[0])
print('rank first',[(a,b)for a,b,T in R[:20]],'time',round(time.perf_counter()-st,3),flush=True)
budget=int(sys.argv[1]);limit=int(sys.argv[2])
for cnt,c,T in R[:limit]:
    w,r,stats=solve(k,n,T,g,budget)
    print(cnt,c,r,stats,'time',round(time.perf_counter()-st,3),flush=True)
    if w:
        json.dump({'T':T.tolist(),'word':w},open('dbflow-group-full8-word.json','w'));break
    if time.perf_counter()-st>180:break
