"""Overlap check for two sparse families (E0 and E1). E1 inserts 1 before first marked cut, then pumps only trailing ones."""
from k6_insertion_direct_overlap import *
S=[]
for lead in ((),(1,)):
 def make(name,pr,tail):return Lang(str(len(lead))+name,fixed(*pr)+fixed(1,1)+[((1,),None)])
 for n,head in [('X',1),('Y',3)]:S.append(make(n,(head,)+lead+(0,1),None))
 for u,v in product(range(2),repeat=2):S.append(make('W'+str(u)+str(v),(2,)+lead+(4 if u else 0,5 if v else 1),None))
 # Base T>=2 ones; V partly changed to marker4. Final suffix is 3, and L0+1=2 if lead.
 for name,h,mark,end in [('V',3,1,3),('V1',3,4,3),('V2',2,4,3),('H',2,4,0)]:
  suf=(end,)+(2,) if lead else (end,)
  S.append(Lang(str(len(lead))+name,fixed(h,5,mark,1)+[((1,),suf[0])]+fixed(*suf[1:])+[((),None)]))
# Test against the direct chart; E1 direct should be suppressed; E0 no direct.
print('internal')
for a,b in product(S,repeat=2):
 for q in range(6):
  for cut in (False,True):
   if a is b and q==0 and not cut:continue
   x=witness(a,b,q,cut)
   if x is not None:print(a.kind,b.kind,q,cut,x)
print('direct')
# Add E2 normally excluded: (2,4,0,1^>=2)
D.append(Lang('E2',fixed(2,4,0,1,1)+[((1,),None)]))
for a,b in product(S,D):
 for q in range(6):
  for cut in (False,True):
   x=witness(a,b,q,cut)
   if x is not None:print(a.kind,b.kind,q,cut,x)

def replay(N):
 import runpy
 from pathlib import Path
 d=runpy.run_path(str(Path(__file__).with_name('sparse-square-k6-sole0-disjoint.py')))
 p={};K=d['K'];swap=d['swap'];add=d['addorbit'];follow=d['follow'];orb=d['orbit'];tr=d['trans'];ones=d['ONES'];star=d['star'];free=d['free']
 T=(1,)*(N-4)
 Q=[add(p,(2,1,4 if u else 0,5 if v else 1)+T)for u,v in product(range(2),repeat=2)]
 for q,(i0,i1,j0,j1)in enumerate(d['SWITCHES']):
  for v,s in enumerate((i0,i1)):
   if s:swap(p,Q[v][q*N+2],Q[2+v][q*N+2])
  for u,s in enumerate((j0,j1)):
   if s:swap(p,Q[2*u][q*N+3],Q[2*u+1][q*N+3])
 z=follow(p,Q[0][0],ones);assert z[Q[0][3*N]]==ones
 x=add(p,(1,1,0,1)+T);y=add(p,(3,1,0,1)+T)
 for q in range(K):swap(p,x[q*N],y[q*N])
 for q in (0,3):swap(p,x[q*N],Q[0][q*N])
 V=(3,5)+T+(3,2);V1=(3,5,4)+T[1:]+(3,2);V2=(2,5,4)+T[1:]+(3,2);H=(2,5,4)+T[1:]+(0,2)
 for s in (V,V1,V2,H):assert free(s);add(p,s)
 swap(p,Q[1][2],V)
 swap(p,tr(orb(V)[2],2),tr(orb(V1)[2],2))
 swap(p,tr(V1,3),tr(V2,3))
 swap(p,tr(orb(V2)[N-2],2),tr(orb(H)[N-2],2))
 z=follow(p,Q[0][0],ones)
 assert all(z[s]==star(3,4)for s in orb(V))and all(z[s]==star(3,1)for s in orb(V1))and all(z[s]==star(3,0)for s in orb(V2))and all(z[s]==ones for s in orb(H));assert len(p)==10*K*N
 return p,z
for n in (6,7,8,10,30,100):
 p,z=replay(n);print('replay E1',n,len(p),'states PASS')
