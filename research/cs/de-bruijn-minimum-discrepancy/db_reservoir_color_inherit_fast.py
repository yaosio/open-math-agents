"""Transfer constant colors by deleting one zero twisted difference.
Adding duplicate letter preserves allowed interval bounds (upper +1,
lower unchanged), so inherited colors are genuine certified candidates.
Domain restriction is heuristic, never an unrestricted negative result."""
import json,sys,itertools,time
from db_reservoir_domains_fast import domains,comps
def inherit(n,k,r,lo,source):
    n0=n-1;B=list(comps(r,k));W0,_,O0,oid0,D0,*_=domains(n0,k,r,lo)
    old={}
    for o,z,j,zz,s,v in source['swaps']:
        if j>=0:old[j]=zz
    W,_,O,oid,D,*_=domains(n,k,r,lo)
    radial=[sum(abs(a-1)for a in z)//2 for z in B]
    out=[];copied=0;zero=0;fallback=0;choices=0
    for o,q in enumerate(O):
        w=list(map(int,W[q[0]]));p=[(w[-1]-w[0]-1)%k]+[(a-b)%k for a,b in zip(w,w[1:])]
        pref=set()
        for i,a in enumerate(p):
            if a!=0:continue
            x=p[:i]+p[i+1:];v=[0]
            for t in x[1:]:v.append((v[-1]-t)%k)
            s=sum(a*k**(n0-1-j)for j,a in enumerate(v));j=oid0[s]
            if j in old:pref.add(old[j])
        zero+=0 in p
        if pref:
            assert pref<=set(D[o]),(o,p,pref,D[o])
            copied+=1;choices+=len(pref)
        else:fallback+=1
        out.append(sorted(pref))
    print('inherited',copied,'of',len(O),'zero diff',zero,'total preferred colors',choices,'fallback',fallback,flush=True)
    for radius in [1,2,3]:
        A=[sorted(set(p)|{d for d in row if radial[d]<=radius})if not p else p for p,row in zip(out,D)]
        # pure empty, all other base domains have uniform color
        print('radius',radius,'color count',sum(map(len,A)),'vs',sum(map(len,D)),flush=True)
    json.dump({'n':n,'k':k,'preferred':out,'radial':radial},open(f'dbcolor-inherit-{n}-{k}.json','w'))
if __name__=='__main__':
 n,k,r=map(int,sys.argv[1:4]);lo=list(map(int,sys.argv[4].split(',')));d=json.load(open(sys.argv[5]));inherit(n,k,r,lo,d)
