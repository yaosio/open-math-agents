#!/usr/bin/env python3
"""Augment profile LP with exact XOR-code multiplicities, rank<=2,
periodic large-fibre spectra. Integer certificates checked for exclusions."""
import pathlib,collections,itertools,json,math,time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
# load definitions without running previous main loop
p=pathlib.Path(__file__).with_name('agent_nine0_spectral_types.py')
exec(compile(p.read_text().split('for j,p in enumerate(P):')[0],str(p),'exec'),globals())
old=json.load(open(root/'agent-nine0-spectral-types.json'))
oldex={(z['profile'],tuple(tuple(x) for x in z['types']),z['B_parity_count']) for z in old['certificates']}
def spectral8():
 h={}
 for k in [4,5]:
  B={0}|{1<<i for i in range(k)}
  for E in itertools.combinations(set(range(1<<k))-B,8-len(B)):
   A=B|set(E); f=collections.Counter(abs(sum((-1)**((c&a).bit_count()&1) for a in A)) for c in range(1,32))
   hist=tuple(f[t] for t in range(0,9,2));h.setdefault(hist,sorted(A))
 return h
s8=spectral8();print('quotient8 spectra',s8,flush=True)
def codebranches(tet,aut):
 if not tet:return [(0,)]
 T=sum(1<<i for i in tet)
 out={(0,T)}
 for p in itertools.product(range(1,4),repeat=len(tet)):
  if len(set(p))<2:continue
  u=sum(1<<i for i,a in zip(tet,p) if a&1);v=sum(1<<i for i,a in zip(tet,p) if a&2)
  code=tuple(sorted((0,u,v,u^v)))
  out.add(code)
 def transform(C,g):return tuple(sorted(sum(1<<i for i,j in enumerate(g) if c>>j&1) for c in C))
 return sorted(C for C in out if all(C<=transform(C,g) for g in aut))
def Bopts(n,rank):
 if rank==0:return [None]
 if rank==1:return list(s8)
 return [(6,8,1)] # four-point tetra in F2^4: abs0=6, abs2=8, abs4=1
# spectral8 counts dim5, rank2 tet projected dim4 ->15 chars, yes.
start=time.monotonic(); cert=[]; survivors=[];summary=[]
for j,p in enumerate(P):
 v0=np.array([list(map(int,r.split())) for r in (d/f'9-0.txt.walsh.{j}').read_text().splitlines()],dtype=np.int64)
 aut=[g for g in G if [p[i] for i in g]==p]; opts=[list(sp[n]) if n<10 else [()] for n in p]
 out=collections.Counter()
 for h in itertools.product(*opts):
  if any(tuple(h[i] for i in g)<h for g in aut):continue
  tets=[i for i,x in enumerate(h) if x==(24,32,7) and p[i]==4]
  aut_h=[g for g in aut if tuple(h[i] for i in g)==h]
  for C in codebranches(tets,aut_h):
   rank=len(C).bit_length()-1
   # an exact prior LP dual excludes some type branches outright
   btypes=([0] if tets else [0,32]) if p[0]==16 else [None]
   for btype in btypes:
    if (j,h,btype) in oldex:continue
    for bh in Bopts(p[0],rank):
     out['tested']+=1
     # Filter by full XOR code; every character's parity mask one of C.
     cpat=np.array([sum(1<<i for i in tets if row[i]==4) for row in v0])
     good=np.isin(cpat,C)
     for i,hi in enumerate(h):
      if hi:
       allowed=[a*a for a,count in zip(range(p[i]%2,p[i]+1,2),hi) if count]
       good=good&np.isin(v0[:,i],allowed)
     v=v0[good];pat=cpat[good]
     M=np.column_stack([np.ones(len(v),dtype=np.int64),v]);b=[63]+[64*n-n*n for n in p]
     for i,hh in enumerate(h):
      if not hh:continue
      for a,count in zip(range(p[i]%2,p[i]+1,2),hh):
       M=np.column_stack((M,(v[:,i]==a*a).astype(np.int64)));b.append(count)
     for a in C:
      M=np.column_stack((M,(pat==a).astype(np.int64)));b.append(64//len(C)-(a==0))
     if btype is not None:
      M=np.column_stack((M,(v[:,0]%16!=0).astype(np.int64)));b.append(btype)
     # B0 periodic-spectral type on the lower-dimensional quotient.
     if bh is not None:
      for a,count in enumerate(bh):
       mag=(2*a)*(1<<rank)
       if p[0]==16:
        Q=(v[:,0]==mag*mag).astype(np.int64)
       else:
        Q=np.isin(v[:,0],[(mag-1)**2,(mag+1)**2]).astype(np.int64)
       M=np.column_stack((M,Q));b.append(count+((64-(64>>rank)) if a==0 else 0))
     U=(-(v[:,0]**2))[:,None];u=[p[0]**4-64*(3*p[0]*p[0]-2*p[0])]
     U=np.column_stack((U,(v[:,0]==p[0]**2).astype(np.int64)));u.append(1)
     label={'profile':j,'types':h,'B_parity_count':btype,'code':C,'quotientB0hist':bh}
     if len(v)==0:out['empty']+=1;cert.append({**label,'empty':True});continue
     r=linprog(np.zeros(len(v)),A_eq=M.T,b_eq=b,A_ub=U.T,b_ub=u,bounds=(0,None),method='highs')
     if r.status==2:
      mat=np.column_stack((M,U));bb=b+u;yy=dual(mat,bb,len(b))
      if yy is None:out['unverified']+=1
      else:out['excluded']+=1;cert.append({**label,'dual':yy,'contradiction':sum(t*a for t,a in zip(yy,bb))})
     else:
      out['feasible' if r.success else 'other']+=1;survivors.append(label);print('SURVIVES',label,'status',r.status,flush=True)
 print('summary',j,out,'seconds',time.monotonic()-start,flush=True);summary.append(dict(out))
json.dump({'certificates':cert,'survivors':survivors,'summary':summary,'quotient8spec':{str(h):a for h,a in s8.items()}},open(root/'agent-nine0-parity-codes.json','w'),indent=2)
