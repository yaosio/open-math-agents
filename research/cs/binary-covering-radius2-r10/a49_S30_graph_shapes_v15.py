"""Exact necessary heavy-edge* histogram constraints; per-vertex affine shape/energy cap."""
from itertools import combinations
from collections import Counter
from math import comb
from a49_rect_vertex_patterns import shapes
from a49_rect_planes import planes
import json,time
R=json.load(open('a49-18-nonzero-vertex-survivors.json'))['30']
skip={(6,6,5,5),(6,5,5,5),(6,6,6,4,3),(6,6,5,4,3)}
plane_closed={(6,5,5,4,3),(6,6,4,4,3,3)}
def solve(h):
 r=tuple(sorted([i+2 for i,c in enumerate(h)for _ in range(c)if i],reverse=True))
 E=sum((i+1)**2*c for i,c in enumerate(h))
 n=len(r);nh=sum(v>=4 for v in r);pairs=list(combinations(range(n),2));ind={p:i for i,p in enumerate(pairs)}
 cap=[min(r[a],r[b])//2 for a,b in pairs]
 D=[comb(v,2)for v in r];need=(sum(D)-h[0]+1)//2
 # affine plane patterns of heavy shift sites. Enumerate numbers of physical planes.
 pp,_=planes(n,nh);pattern=set();nodes=0;stat=Counter()
 for ps in pp:
  cells=[tuple(ind[p]for p in combinations(P,2))for P in ps]
  limits=[comb(c,2)for c in cap]
  ee=[0]*len(pairs)
  def gen(k):
   if k==len(cells):
    t=tuple(ee)
    if t in pattern:return
    pattern.add(t)
    cs=[next((i for i in range(2,c+1)if comb(i,2)==v),0)if v else 1 for c,v in zip(cap,ee)]
    if any(not v for v in cs):return
    fixed=[ee[i]>0 for i in range(len(ee))]
    if any(fixed)and r in plane_closed:return
    if sum(cs)<need:return
    deg=D.copy();counts=[[0,0,0,0]for _ in r];mass=[v-1 for v in r]
    for i,(a,b) in enumerate(pairs):
     if fixed[i]:
      c=cs[i];deg[a]-=c;deg[b]-=c;counts[a][c-1]+=1;counts[b][c-1]+=1
      mass[a]+=r[b]-1;mass[b]+=r[a]-1
    if min(deg)<0:return
    choices=[i for i in range(len(pairs))if not fixed[i]]
    # Precompute possible neighborhood signatures. Shape count includes light neighbors (simple).
    allowed=[]
    for i,v in enumerate(r):
     allowed.append([p for p in shapes(v)if tuple(p[1:])==tuple(counts[i][1:])])
     if not allowed[-1]:return
    fixedcount=sum(cs[i]for i in range(len(ee))if fixed[i])
    chosen=set()
    def search(j,edges):
     nonlocal nodes
     nodes+=1
     if edges+len(choices)-j<need:return
     # each simple edge uses one light degree otherwise
     if j==len(choices):
      if edges<need or (h[0]-sum(deg))%2 or sum(deg)>h[0]:return
      for i,v in enumerate(r):
       # precise lower mass in span of local X
       L=mass[i]+deg[i]
       p=tuple([counts[i][0]+deg[i]]+counts[i][1:])
       if p not in allowed[i]:return
       if 98<E<=110 and v==6 and any(p[1:]):return
       if 98<E<=110 and v==6 and L>=24:return
       if 98<E<=110 and v==6 and L>=26:return
       if E==98:
        if L>=33:return # affine rank<=5 (r<=6)
        if v==6 and L>=23 and any(p[1:]):return # all lower rank triple covering
        if v==6 and L>=24:return # all E98..110 L24 quotient profiles impossible
        if v==6 and h[1]<=1 and L>=23:return # mass23 profile needs 3 r3
        if v==6 and L==24 and h[1]<=1:
         nei=[r[b if a==i else a]for k,(a,b) in enumerate(pairs)if (fixed[k]or k in chosen) and i in (a,b)]
         if sorted(nei)==[4,4]:return # even root residual XOR contradiction
      stat['valid']+=1
      stat[('maxL6',max(mass[i]+deg[i]for i,v in enumerate(r)if v==6))]+=1
      return
     a,b=pairs[choices[j]]
     if deg[a] and deg[b]:
      deg[a]-=1;deg[b]-=1;counts[a][0]+=1;counts[b][0]+=1;mass[a]+=r[b]-1;mass[b]+=r[a]-1
      chosen.add(choices[j]);search(j+1,edges+1);chosen.remove(choices[j])
      deg[a]+=1;deg[b]+=1;counts[a][0]-=1;counts[b][0]-=1;mass[a]-=r[b]-1;mass[b]-=r[a]-1
     search(j+1,edges)
    search(0,fixedcount)
    return
   c=cells[k];M=min(limits[i]-ee[i]for i in c)
   for v in range(M+1):
    if v:
     for i in c:ee[i]+=1
    gen(k+1)
   for i in c:ee[i]-=M
  gen(0)
 return stat,nodes,len(pattern)
start=time.monotonic()
for h in R:
 if sum((i+1)**2*c for i,c in enumerate(h))<98 or any(h[5:]):continue
 r=tuple(sorted([i+2 for i,c in enumerate(h)for _ in range(c)if i],reverse=True))
 if r in skip:continue
 st,n,p=solve(h);print(r,'energy',sum((i+1)**2*c for i,c in enumerate(h)),'stats',st,'nodes',n,'patterns',p,'time',time.monotonic()-start,flush=True)
