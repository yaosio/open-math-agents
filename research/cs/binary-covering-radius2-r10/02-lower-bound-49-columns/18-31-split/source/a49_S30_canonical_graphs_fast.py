"""Exact necessary heavy-edge* histogram constraints; per-vertex affine shape/energy cap."""
from itertools import combinations,permutations,product
from collections import Counter
from math import comb
from a49_rect_vertex_patterns import shapes
from a49_rect_planes import planes
import json,time
R=json.load(open('a49-18-nonzero-vertex-survivors.json'))['30']
skip={(6,5,5,4,3),(6,6,5,3,3),(6,6,5,5),(6,5,5,5),(6,6,6,4,3),(6,6,5,4,3)}
plane_closed={(6,5,5,4,3),(6,6,4,4,3,3)}
def solve(h):
 r=tuple(sorted([i+2 for i,c in enumerate(h)for _ in range(c)if i],reverse=True))
 E=sum((i+1)**2*c for i,c in enumerate(h))
 n=len(r);nh=sum(v>=4 for v in r);pairs=list(combinations(range(n),2));ind={p:i for i,p in enumerate(pairs)}
 cap=[min(r[a],r[b])//2 for a,b in pairs]
 D=[comb(v,2)for v in r];need=(sum(D)-h[0]+1)//2
 # affine plane patterns of heavy shift sites. Enumerate numbers of physical planes.
 pp,_=planes(n,nh);pattern=set();nodes=0;stat=Counter();canonical=set()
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
       if E==102 and v==6 and not any(p[1:]) and L>=29:return
       if E==98:
        if L>=33:return # affine rank<=5 (r<=6)
        if v==6 and L>=24 and any(p[1:]):return # all lower rank triple covering
        if v==6 and L>=25:return # S30 local r3 requirement
      stat['valid']+=1
      S=tuple(cs[i] if fixed[i] or i in chosen else 0 for i in range(len(pairs)))
      # color refinement by local edge signature and weighted neighbor colors.
      A=[[0]*n for _ in r]
      for edge,(u,v) in enumerate(pairs):A[u][v]=A[v][u]=S[edge]
      colors=list(r)
      for _ in range(n):
       sig=[(colors[i],tuple(sorted((colors[j],A[i][j])for j in range(n)if i!=j)))for i in range(n)]
       # preserve multiplicity ordering; refine classes only, no permutation of distinct r.
       ss={v:i for i,v in enumerate(sorted(set(sig),reverse=True))}
       new=[ss[v]for v in sig]
       if len(set(new))==len(set(colors)):break
       colors=new
      # sort first by r, then invariant signature from stabilized partition.
      groups=[]
      key0=[(r[i],sig[i])for i in range(n)]
      for v in sorted(set(key0),reverse=True):
       groups.append(list(permutations([i for i in range(n)if key0[i]==v])))
      key=min(tuple(A[p[a]][p[b]]for a,b in pairs)for ps in product(*groups)for p in [tuple(i for g in ps for i in g)])
      canonical.add(key)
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
 return stat,nodes,len(pattern),sorted(canonical)
start=time.monotonic();out=[]
for h in R:
 if sum((i+1)**2*c for i,c in enumerate(h))<98 or any(h[5:]):continue
 r=tuple(sorted([i+2 for i,c in enumerate(h)for _ in range(c)if i],reverse=True))
 if r in skip:continue
 st,n,p,c=solve(h);out.append({'r':r,'h':h,'graphs':c});print('canon',len(c),r,'energy',sum((i+1)**2*c for i,c in enumerate(h)),'stats',st,'nodes',n,'patterns',p,'time',time.monotonic()-start,flush=True)

json.dump(out,open('a49-S30-canonical-graphs.json','w'))
