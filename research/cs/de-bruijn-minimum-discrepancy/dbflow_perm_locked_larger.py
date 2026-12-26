import sys,time,itertools,json,numpy as np
from dbflow_perm_locked import solve
from dbflow_hall import classdata
from dbbox_general import offsets
k=int(sys.argv[1]);budget=int(sys.argv[2]);n=3
cs=json.load(open(f'distinct-triple-group-{k}.json'))['cycles']
# First try the same two incomparability pattern that succeeded for k7,
# nearby patterns, then other well-structured short chains.
m=k-1;P=list(itertools.combinations(range(m),2));cases=[]
for code in (6,9,5,10,21,22,26,1,2,0,1047,1055,1151,1198,1199):
    T=classdata(k,n,code)
    if all(T[i,j]+T[j,l]>=T[i,l]for i,j,l in itertools.permutations(range(m),3)):
        cases.append((str(code),T))
# two incomparable pairs at various chain locations, plus groups of three
def comps(m):
    if m==0:yield []
    for a in (1,2,3):
        if a<=m:
            for b in comps(m-a):yield [a]+b
for g in comps(m):
    if g.count(2)>=1 and sum(a-1 for a in g)<=3:
        lev=[j for j,a in enumerate(g)for _ in range(a)];T=np.zeros((m,m),dtype=np.int8)
        for i,j in P:T[i,j]=int(lev[i]==lev[j]);T[j,i]=n-T[i,j]
        cases.append(('levels'+''.join(map(str,g)),T))
for name,mode in [('anchorcyclic','anchorcyclic'),('order','order')]:cases.append((name,offsets(k,n,mode)))
seen=set();st=time.perf_counter()
for name,T in cases:
    key=tuple(T.flat)
    if key in seen:continue
    seen.add(key);w,r,stats=solve(k,T,cs,budget)
    print(k,name,r,stats,'sec',round(time.perf_counter()-st,3),flush=True)
    if w:
        json.dump({'T':T.tolist(),'word':w,'class':name},open(f'dbflow-perm-locked-{k}.json','w'));break
    if time.perf_counter()-st>240:break
