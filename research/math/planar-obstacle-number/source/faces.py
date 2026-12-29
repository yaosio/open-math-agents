"""Exact nonedge-to-face incidence for a connected straight-line graph.
Integer/rational points in general position (or no collinear incident edge rays).
No sampling or polygon clipping; Fraction segment intersections and DCEL wedges.
"""
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import combinations
from bisect import bisect_right
from collections import defaultdict

def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def scale(a,t):return (a[0]*t,a[1]*t)
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def upper(a):return a[1]>0 or (a[1]==0 and a[0]>=0)
def cmpang(a,b):
    if upper(a)!=upper(b):return -1 if upper(a) else 1
    c=cross(a,b)
    return -1 if c>0 else 1 if c<0 else 0
def inter(a,b,c,d):
    x=sub(b,a);y=sub(d,c);z=sub(c,a);den=cross(x,y)
    if not den:return None
    return F(cross(z,y),den),F(cross(z,x),den)
class Arrangement:
    def __init__(self,points,edges):
        self.P=[tuple(map(F,p)) for p in points]
        self.edges=sorted(set(tuple(sorted(e)) for e in edges))
        self.eset=set(self.edges)
        n=len(points)
        E=self.edges;P=self.P
        cuts=[{F(0),F(1)} for _ in E]
        for i,(u,v) in enumerate(E):
            for j,(w,z) in enumerate(E[:i]):
                if len({u,v,w,z})<4:continue
                q=inter(P[u],P[v],P[w],P[z])
                if q and 0<q[0]<1 and 0<q[1]<1:
                    cuts[i].add(q[0]);cuts[j].add(q[1])
        vert=list(P);ids={p:i for i,p in enumerate(P)};adj=defaultdict(set)
        path=[];ts=[]
        for i,(u,v) in enumerate(E):
            t=sorted(cuts[i]);ts.append(t);a=P[u];b=sub(P[v],a);s=[]
            for z in t:
                p=add(a,scale(b,z))
                if p not in ids:ids[p]=len(vert);vert.append(p)
                s.append(ids[p])
            path.append(s)
            for a,b in zip(s,s[1:]):adj[a].add(b);adj[b].add(a)
        self.vert=vert;self.ids=ids;self.ts=ts;self.path=path
        # Each graph vertex has positive degree; the graph is connected by assumption.
        assert len(adj)==len(vert)
        dirs={}
        for i in adj:
            dirs[i]=sorted(adj[i],key=cmp_to_key(lambda a,b:cmpang(sub(vert[a],vert[i]),sub(vert[b],vert[i]))))
            # collinear opposite rays OK; duplicate outward rays would mean overlapping edges
            assert all(cmpang(sub(vert[x],vert[i]),sub(vert[y],vert[i]))!=0 for x,y in zip(dirs[i],dirs[i][1:]))
        self.dirs=dirs
        loc={i:{v:j for j,v in enumerate(ds)} for i,ds in dirs.items()}
        face={};cycles=[];areas=[]
        for u in dirs:
            for v in dirs[u]:
                if (u,v) in face:continue
                f=len(cycles);cyc=[];a,b=u,v
                while (a,b) not in face:
                    face[a,b]=f;cyc.append(a)
                    a,b=b,dirs[b][(loc[b][a]-1)%len(dirs[b])]
                assert (a,b)==(u,v)
                area=sum(cross(vert[x],vert[y]) for x,y in zip(cyc,cyc[1:]+cyc[:1]))
                cycles.append(cyc);areas.append(area)
        self.face=face;self.cycles=cycles;self.areas=areas
        self.outer=min(range(len(areas)),key=areas.__getitem__)
        assert sum(areas)==0
        assert len(cycles)==len(face)//2-len(vert)+2, 'connected Euler formula failed'
    def wedge(self,u,ray):
        ds=self.dirs[u];p=self.vert[u];i=0
        while i<len(ds) and cmpang(sub(self.vert[ds[i]],p),ray)<0:i+=1
        # query cannot lie along an edge ray (no three original vertices collinear)
        if i<len(ds):assert cmpang(sub(self.vert[ds[i]],p),ray)!=0
        return self.face[u,ds[(i-1)%len(ds)]]
    def faces_for(self,u,v):
        a,b=self.P[u],self.P[v];ray=sub(b,a)
        fs={self.wedge(u,ray)}
        q=defaultdict(list)
        for i,(w,z) in enumerate(self.edges):
            if u in (w,z) or v in (w,z):continue
            r=inter(a,b,self.P[w],self.P[z])
            if r and 0<r[0]<1 and 0<r[1]<1:q[r[0]].append((i,r[1]))
        for t,evs in sorted(q.items()):
            p=add(a,scale(ray,t))
            if p in self.ids:fs.add(self.wedge(self.ids[p],ray));continue
            assert len(evs)==1
            i,s=evs[0];j=bisect_right(self.ts[i],s)-1
            x,y=self.path[i][j:j+2]
            if cross(sub(self.vert[y],self.vert[x]),ray)<0:x,y=y,x
            fs.add(self.face[x,y])
        return fs
    def incidence(self):
        return {uv:self.faces_for(*uv) for uv in combinations(range(len(self.P)),2) if uv not in self.eset}
