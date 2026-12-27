#!/usr/bin/env python3
"""Direct scalar+diag(1,1,1,w) projections using W3 quotient arithmetic."""
import itertools,collections,pathlib,time,json
root=pathlib.Path(__file__).parent
exec(compile((root/'agent_projective48_orbits.py').read_text().split('P=sorted')[0],str(root/'agent_projective48_orbits.py'),'exec'))
def sc(v,a):return scale(v,a)&63
P=sorted({rep(v) for v in range(1,64)});I={p:i for i,p in enumerate(P)}
assert len(P)==21
F=[{sc(p,a) for a in (1,2,3)} for p in P]
def gen(v,k):
 a=[(v>>(2*i))&3 for i in range(3)]
 if k==0:a[0],a[1]=a[1],a[0]
 if k==1:a[1],a[2]=a[2],a[1]
 if k==2:a[0]=mul(a[0],2)
 if k==3:a[0]^=a[1]
 if k==4:a=[mul(x,x) for x in a]
 return I[rep(sum(x<<(2*i) for i,x in enumerate(a)))]
G=[tuple(gen(p,k) for p in P) for k in range(5)]
def combos(m):
 R=set(itertools.combinations(range(21),m));out=[]
 while R:
  x=min(R);R.remove(x);Q=[x]
  for t in Q:
   for g in G:
    y=tuple(sorted(g[i] for i in t))
    if y in R:R.remove(y);Q.append(y)
  out.append((x,len(Q)))
 return out
D={}
for i,j in itertools.combinations(range(21),2):
 D[i,j]=D[j,i]=tuple(I[rep(P[i]^sc(P[j],a))] for a in (1,2,3))
out=[];stats=collections.Counter();t=time.monotonic()
for m in [3,4]:
 shapes=combos(m);print('m',m,'shapes',shapes,flush=True)
 for e in [0,1]:
  k=16-3*m-e; assert k in (3,4,6,7)
  for T1,sz in shapes:
   A1=set().union(*(F[i] for i in T1))
   if e:A1.add(0)
   n=collections.Counter(a^b for a,b in itertools.combinations(A1,2))
   assert all(n[x]==n[rep(x)] for x in range(1,64))
   req1=[max(0,4-3*n[p]) for p in P]
   req2=[max(0,4-2*n[p]) for p in P]
   cross=[[sum((a^p) in A1 for a in F[i]) for p in P] for i in range(21)]
   # u=0 outside W has ≥|A1|≥9, automatic.
   need2=[i for i,r in enumerate(req2) if r]
   need1=[i for i,r in enumerate(req1) if r]
   checked=0;cnt=0
   for T0 in itertools.combinations(range(21),k):
    checked+=1
    if any(sum(cross[i][j] for i in T0)<req2[j] for j in need2):continue
    stats['cross-pass']+=1
    o=[0]*21
    for i in T0:o[i]+=1
    for i,j in itertools.combinations(T0,2):
     for a in D[i,j]:o[a]+=1
    if any(o[j]<req1[j] for j in need1):continue
    cnt+=1
    A0=set().union(*(F[i] for i in T0))
    Sset=A0|{a|(u<<6) for a in A1 for u in (1,2,3)}
    assert len(Sset)==48
    mm=collections.Counter(a^b for a,b in itertools.combinations(Sset,2));assert len(mm)==255 and min(mm.values())>=4
    out.append({'T1':T1,'T0':T0,'pole':e,'points':sorted(Sset),'A1orbit':sz})
   stats['tested']+=checked
   print('m',m,'pole',e,'T1',T1,'k',k,'tested',checked,'capacity',cnt,flush=True)
print('TOTAL',stats,'solutions',len(out),'sec',time.monotonic()-t)
json.dump(out,open(root/'agent-projective48-31-candidates.json','w'),indent=2)
