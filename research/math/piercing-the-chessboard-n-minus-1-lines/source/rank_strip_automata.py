"""Overapproximate all generic ascending strips by 5x5 sliding-window DFAs.
Each slope chamber fixes the order of all 50 cell strip-boundary intercept
events. Moving one rank along (1,1) shifts intercept by -(1-s). Exact
rational pair of consecutive mask feasibility gives directed transitions.
Paths may change exact slope within the chamber at successive steps, so
this is a safe relaxation, not a converse.
"""
from fractions import Fraction as Q
from itertools import combinations
import json
S=[(x,y) for x in range(5) for y in range(5)]
# boundary b = a + t*s. doubled integer coefficients.
def event(x,y,side):return (2*y+side,-2*x+side)
events=[event(x,y,z) for x,y in S for z in (-1,1)]
def val(e,s):return (e[0]+e[1]*s)/2

def chambers():
    crit={Q(0),Q(1)}
    for a,b in combinations(events,2):
        if a[1]!=b[1]:
            s=Q(b[0]-a[0],a[1]-b[1])
            if 0<s<1:crit.add(s)
    R=sorted(crit)
    return list(zip(R,R[1:]))

def slope_pair_possible(c,lo0,hi0,lo1,hi1):
    # b0 belongs to interval0 and interval1 + (1-s).
    lower,upper=c
    def shift(e):return None if e is None else (e[0]+2,e[1]-2)
    for lo in (lo0,shift(lo1)):
        if lo is None:continue
        for hi in (hi0,shift(hi1)):
            if hi is None:continue
            a=lo[0]-hi[0];b=lo[1]-hi[1] # a+b*s<0.
            if not b:
                if a>=0:return False
            elif b>0:upper=min(upper,Q(-a,b))
            else:lower=max(lower,Q(-a,b))
    return lower<upper
def trans_mask(m):
    return sum(1<<(5*y+x) for i,(x,y) in enumerate(S) if m>>i&1)

def build():
    out=[]
    for L,H in chambers():
        s=(L+H)/2
        # Sweeping b down, crossing upper endpoint enters, lower leaves.
        ev=sorted(set(events),key=lambda e:val(e,s),reverse=True)
        assert len({val(e,s) for e in ev})==len(ev)
        ends=[None]+ev+[None]
        windows=list(zip(ends[1:],ends[:-1])) # lo,hi decreasing b
        masks=[]
        for lo,hi in windows:
            b=((val(lo,s)+val(hi,s))/2 if lo is not None and hi is not None
                else val(lo,s)+1 if lo is not None else val(hi,s)-1)
            m=sum(1<<i for i,(x,y) in enumerate(S) if abs(y-s*x-b)<(1+s)/2)
            masks.append(m)
        adj=[]
        for i,(lo,hi) in enumerate(windows):
            nexts=[]
            for j in range(i,len(windows)):
                if slope_pair_possible((L,H),lo,hi,*windows[j]):
                    # Exact shared coordinates between sliding windows.
                    for x in range(1,5):
                        for y in range(1,5):
                            assert ((masks[i]>>(5*x+y))&1)==((masks[j]>>(5*(x-1)+y-1))&1)
                    nexts.append(j)
            adj.append(nexts)
        out.append({'slope_range':[str(L),str(H)],'swap':False,'masks':masks,'next':adj})
        out.append({'slope_range':[str(L),str(H)],'swap':True,'masks':[trans_mask(m) for m in masks],'next':adj})
    return out
if __name__=='__main__':
    P=build()
    print('profiles',len(P),'states',sum(len(p['masks']) for p in P),'edges',sum(sum(map(len,p['next'])) for p in P))
    for p in P[::2]:print(p['slope_range'],len(p['masks']),sum(map(len,p['next'])),sum(i in q for i,q in enumerate(p['next'])))
    print(json.dumps(P))
