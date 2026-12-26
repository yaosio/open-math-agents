"""Scout difference-dependent shift registers inside a fixed voltage box.
Each candidate feedback f maps last difference to head increment. Exact
compatible orbit embeddings, not a full conjecture search. Use cheap
label-cycle divisibility before testing lifted paths."""
import sys,time,json,random,math,numpy as np
from collections import defaultdict
from dbflow_voltage_fast import qgraph_fast

def scout(k,n,C,seconds=20):
    V,E=qgraph_fast(k,n,C);H=k**(n-1);M=len(E)
    lab=[[]for _ in range(H)];out=[{}for _ in V]
    for i,(a,b,l,z,r)in enumerate(E):lab[l].append(i);out[a][l]=i
    # after shifting word (0,x1,...,x[n-1]), append f(last difference)
    D=np.array([[(i//k**j)%k for j in range(n-1,-1,-1)] for i in range(H)])
    classes=(D[:,-1]-D[:,-2])%k
    shifts=D[:,1]
    nextbase=np.array([sum(((row[j]-row[1])%k)*k**(n-1-(j-1)) for j in range(1,n)) for row in D])
    # above powers shift already: j=1 exponent n-1, last existing exponent1
    L=np.array([e[2]for e in E]);eclasses=classes[L]
    tab=np.full((k,M),-1,dtype=np.int32)
    nexttab=np.array([nextbase+(f-shifts)%k for f in range(k)])
    assert nexttab.min()>=0 and nexttab.max()<H
    for f in range(k):
        for i,(a,b,l,z,r)in enumerate(E):
            tab[f,i]=out[b].get(int(nexttab[f,l]),-1)
    def check(f,detail=False):
        f=np.array(f);p=nexttab[f[classes],np.arange(H)]
        assert len(set(p))==H
        seen=set();orbs=[];score=0
        for l in range(H):
            if l in seen:continue
            cyc=[l];a=int(p[l]);seen.add(l)
            while a!=l:cyc.append(a);seen.add(a);a=int(p[a])
            if len(cyc)%k:continue
            es=[]
            for i in lab[l]:
                j=i
                for q in cyc:
                    j=tab[f[classes[q]],j]
                    if j<0:break
                if j==i:es.append(i)
            if es:
                score+=len(cyc);orbs.append((cyc,es))
        return (score,orbs)if detail else score
    st=time.perf_counter();rng=random.Random(19);best=-1;seen={};current=[1]*k;cur=check(current);it=0
    while time.perf_counter()-st<seconds:
        q=current[:]
        j=rng.randrange(k);q[j]=rng.randrange(k);t=tuple(q)
        if t not in seen:seen[t]=check(q)
        v=seen[t];it+=1
        if v>best:
            best=v;B=q[:];print('best',k,n,best,'of',H,'f',q,'seen',len(seen),'time',round(time.perf_counter()-st,3),flush=True)
            d,orbs=check(q,True);json.dump({'C':C,'f':q,'score':d,'orbits':orbs},open(f'dbfeedback-{n}-{k}.json','w'))
        if v>=cur or rng.random()<math.exp((v-cur)/max(2,H/40)):current=q;cur=v
        if it%500==0:current=[rng.randrange(k)for _ in range(k)];cur=check(current)
    print('final',best,'of',H,'evaluated',len(seen),'elapsed',round(time.perf_counter()-st,3),flush=True)

if __name__=='__main__':
    n,k=int(sys.argv[1]),int(sys.argv[2]);C=list(map(int,sys.argv[3].split(',')));scout(k,n,C,float(sys.argv[4]))
