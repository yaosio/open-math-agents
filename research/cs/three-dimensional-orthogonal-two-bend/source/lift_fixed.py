"""Exact inverse smoothing of a fixed drawing up to order-preserving stretching.

Original vertices and unaffected route coordinate orders are preserved, as are
the six freed endpoint ports. New vertex levels include all old levels and
every open gap. Each axis has at most TWO repeated-axis spokes, because the
new vertex has only two signed ports on that axis: two representatives per
open free-depth gap plus old levels suffice to realize every weak order.
Necessary port-domain solver filters centers before constructing routes.
"""
from itertools import product,combinations
from bisect import bisect_left
from free_bend_order import Edge,route,self_ok,pair_ok,verify
from local_lift import axis,signport
from smoothing_ports import fast,build,PORTS
from sweep_verify import sweep_verify
import time,json,pathlib

def ranks(values,points):
    return [2*bisect_left(values,x)+(1 if x in values else 0) for x in points]

def representatives(values,count=1):
    out=[values[0]-j for j in range(1,count+1)]
    for a,b in zip(values,values[1:]):
        out.append(a);out.extend(a+j for j in range(1,count+1) if a+j<b)
    out.extend([values[-1]]+[values[-1]+j for j in range(1,count+1)])
    return sorted(set(out))

def solve(pos,edges,R,selected):
    assert len(selected)==3 and len(set(selected))==3
    ids=[v for j in selected for v in (edges[j].u,edges[j].v)]
    assert len(set(ids))==6
    free=[z for j in selected for z in (signport(*R[j][0]),signport(*R[j][-1][::-1]))]
    ep=[pos[i] for i in ids];possible,_=fast(ep,free,all_centers=True)
    stats={'centers':0,'port_centers':0,'geometric_candidates':0,'dfs':0}
    if not possible:return None,stats
    vv=[sorted({p[i] for p in pos}|{p[i] for r in R for seg in r for p in seg}) for i in range(3)]
    maps=[{v:20*(j+1) for j,v in enumerate(s)} for s in vv]
    def mappt(p):return tuple(maps[i][p[i]] for i in range(3))
    pos=[mappt(p) for p in pos];R=[[(mappt(a),mappt(b)) for a,b in rr] for rr in R]
    oldE=[e for k,e in enumerate(edges) if k not in selected]
    oldR=[r for k,r in enumerate(R) if k not in selected]
    ep=[pos[i] for i in ids];el=[sorted({p[i] for p in ep}) for i in range(3)]
    size=tuple(2*len(s)+1 for s in el)
    levels=[list(m.values()) for m in maps]
    centers=[sorted(set(s+[(a+b)//2 for a,b in zip(s,s[1:])]+[s[0]-10,s[-1]+10])) for s in levels]
    # each geometric center assigned rank among ENDPOINT coordinates (not all bends).
    eranks=[dict(zip(centers[i],ranks(el[i],centers[i]))) for i in range(3)]
    for v in product(*centers):
        stats['centers']+=1
        a,b,c=(eranks[i][v[i]] for i in range(3))
        if not (possible>>(a*size[1]*size[2]+b*size[2]+c)&1):continue
        if v in pos:continue
        stats['port_centers']+=1
        newpos=pos+[v];end=len(pos)
        depth=[representatives(sorted(set(l)|{v[i]}),2) for i,l in enumerate(levels)]
        choices=[]
        for u,source in zip(ids,free):
            a,sa=source;opts=[]
            words=[(a,)]+[(a,b) for b in range(3) if b!=a]+[(a,b,c) for b in range(3) if b!=a for c in range(3) if c!=b]
            for word in words:
                e=Edge(u,end,word)
                dd=depth[a] if len(word)==3 and word[0]==word[-1] else [None]
                for d in dd:
                    r=route(newpos,e,d)
                    if not r or signport(*r[0])!=source:continue
                    if not self_ok(newpos,e,r):continue
                    target=signport(*r[-1][::-1])
                    if not all(pair_ok(newpos,e,f,r,t) for f,t in zip(oldE,oldR)):continue
                    opts.append((PORTS.index(target),e,r))
            if not opts:break
            choices.append(opts);stats['geometric_candidates']+=len(opts)
        if len(choices)!=6:continue
        # Most constrained family first; update all remaining candidates.
        def pick(families,chosen):
            stats['dfs']+=1
            if not families:return chosen
            f=min(families,key=len)
            for port,e,r in f:
                g=[];ok=True
                for other in families:
                    if other is f:continue
                    allowed=[(j,a,b) for j,a,b in other if j!=port and pair_ok(newpos,e,a,r,b)]
                    if not allowed:ok=False;break
                    g.append(allowed)
                if ok:
                    ans=pick(g,chosen+[(port,e,r)])
                    if ans is not None:return ans
            return None
        ans=pick(choices,[])
        if ans is not None:
            ne=oldE+[e for _,e,r in ans];nr=oldR+[r for _,e,r in ans]
            assert sweep_verify(newpos,ne,nr) and verify(newpos,ne,nr)
            return (newpos,ne,nr),stats
    return None,stats

def replay():
    j=json.load(open(pathlib.Path(__file__).resolve().parent.parent/'certificates/k7-smoothing-port-obstruction.json'))
    P=list(map(tuple,j['pos']));R=[[(tuple(a),tuple(b)) for a,b in r] for r in j['routes']]
    E=[Edge(*uv,tuple(axis(a,b) for a,b in r)) for uv,r in zip(j['edges'],R)]
    index={tuple(uv):i for i,uv in enumerate(j['edges'])}
    t=time.monotonic();yes=no=0
    for i,selected in enumerate(j['good']):
        ans,st=solve(P,E,R,[index[tuple(e)] for e in selected])
        if ans:yes+=1
        else:no+=1
        print(i,selected,bool(ans),st,flush=True)
    print('compatible matchings:',yes,'actual liftable,',no,'not; plus',len(j['bad']),'port-incompatible; seconds',time.monotonic()-t)
if __name__=='__main__':replay()
