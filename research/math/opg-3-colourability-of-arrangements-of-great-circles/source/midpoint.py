"""Exact midpoint/half-difference quotient and triangle linear kernels over GF(3)."""
from face_sweep import *

def ht(c):
 h=[(a+b)%3 for a,b in zip(c[::2],c[1::2])];t=[(c[2*i]+h[i])%3 for i in range(len(h))];return h,t

def unht(h,t):return [c for a,b in zip(h,t) for c in ((-a+b)%3,(-a-b)%3)]

def compatible(h,t,E):return all((h[i]!=h[j])==(t[i]==((-1)**s*t[j])%3) for i,j,s in E)

def triangle_rows(F,arcs):
 # Every antipodal triangle pair gives one h sum and one signed t sum.
 H=[];T=[];seen=set()
 for es in F.values():
  if len(es)!=3:continue
  vs=sorted(arcs[e][0] for e in es);assert len(set(vs))==3
  key=tuple(v//2 for v in vs)
  if key in seen:continue
  seen.add(key);H.append({v//2:1 for v in vs});T.append({v//2:(2 if v&1 else 1) for v in vs})
 return H,T

def rank(rows):
 piv={}
 for r in rows:
  r=dict(r)
  while r:
   p=min(r);a=r[p]
   if p not in piv:
    piv[p]={k:(a*v)%3 for k,v in r.items()};break
   for k,b in piv[p].items():
    v=(r.get(k,0)-a*b)%3
    if v:r[k]=v
    else:r.pop(k,None)
 return len(piv),piv

def collapses(h,E):
 # Signed component roots after unequal-midpoint edges are fixed; unbalanced
 # components force t=0. Test equal-midpoint edges for immediate contradiction.
 adj=[[] for i in h]
 for u,v,s in E:
  if h[u]!=h[v]:adj[u].append((v,s));adj[v].append((u,s))
 root=[-1]*len(h);phase=[0]*len(h);bad=set();cnt=0
 for i in range(len(h)):
  if root[i]>=0:continue
  root[i]=i;cnt+=1;Q=[i]
  for u in Q:
   for v,s in adj[u]:
    p=phase[u]^s
    if root[v]<0:root[v]=i;phase[v]=p;Q.append(v)
    elif phase[v]!=p:bad.add(i)
 for u,v,s in E:
  if h[u]==h[v] and root[u]==root[v] and (root[u] in bad or phase[u]^phase[v]^s==0):return None
 return cnt,len(bad)

def run(z,c=None):
 P,E,a,F=swept_faces(z);H,T=triangle_rows(F,a);rh,_=rank(H);rt,_=rank(T);n=len(P)
 if c is None:c=sat(P,E,'full',budget=100000)['coloring']
 if c is not None:
  h,t=ht(c);assert unht(h,t)==c and compatible(h,t,E)
  assert all(sum(v*h[k] for k,v in r.items())%3==0 for r in H)
  assert all(sum(v*t[k] for k,v in r.items())%3==0 for r in T)
  assert collapses(h,E) is not None
  return n,len(H),rh,rt,collapses(h,E),len(set(h))
 return n,len(H),rh,rt,None,None
if __name__=='__main__':
 z=json.load(open(sys.argv[1]))['integer_normals'];print('26 witness',run(z),flush=True)
 rng=random.Random(71488)
 for n in (8,16,26,40,80):
  z=[(rng.randrange(-100000,100001),rng.randrange(-100000,100001),1) for _ in range(n)];print('random',n,run(z),flush=True)

def binary_rank(rows):
 piv={}
 for r in rows:
  while r:
   k=r.bit_length()-1
   if k not in piv:piv[k]=r;break
   r^=piv[k]
 return len(piv),piv

def edge_partition(z,c=None):
 P,E,A,F=swept_faces(z);m=len(E);rows=[];cycles=[];seen=set()
 for es in F.values():
  ee=tuple(sorted(e//2 for e in es));assert len(set(ee))==len(ee)
  if ee in seen:continue
  seen.add(ee);cycles.append(ee)
  if len(ee)==3:rows.extend([(1<<ee[0])^(1<<ee[1]),(1<<ee[0])^(1<<ee[2])])
  if len(ee)==4:rows.append(sum(1<<e for e in ee))
 r,_=binary_rank(rows)
 if c is None:c=sat(P,E,'full',budget=100000)['coloring']
 if c is not None:
  h,t=ht(c);H=sum((h[u]!=h[v])<<e for e,(u,v,s) in enumerate(E));assert all((H&x).bit_count()%2==0 for x in rows)
  assert all(sum((H>>e)&1 for e in C) not in (1,len(C)-1) for C in cycles)
 return m,r,m-r,Counter(map(len,cycles))
