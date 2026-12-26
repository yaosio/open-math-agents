"""Exact cover of the new triples, with local excursion paths returning
to their old vertex. The old Euler-tour order is not changed.
Pair-profile compression avoids a Cartesian product of placements x
pair differences x start states. Restricted totalgap parameter <4 is
a deliberate heuristic restriction, never a proof of full impossibility.
"""
import sys,json,time,itertools
from collections import defaultdict
from lift_order3 import CNF,check,z3solve
from excursions import paths
class CNF2(CNF):
 def one(self,vs):
  vs=list(vs);self.add(*vs)
  if len(vs)<=6:
   for a,b in itertools.combinations(vs,2):self.add(-a,-b)
  else:
   # Linear sequential at-most-one.
   prev=None
   for a in vs[:-1]:
    b=self.var();self.add(-a,b)
    if prev is not None:self.add(-prev,b);self.add(-a,-prev)
    prev=b
   self.add(-vs[-1],-prev)
def profile(seq,p,q):
 d=lo=hi=0
 for c in seq:
  d+=(c==p)-(c==q);lo=min(lo,d);hi=max(hi,d)
 return d,lo,hi
def gen(w,totalgap,puresym=-1):
 k=max(w)+1;K=k+1;N=len(w)
 pairs=list(itertools.combinations(range(K),2));F=CNF2()
 D=[[[F.var()for _ in range(4)]for p in pairs]for i in range(N)]
 for i in D:
  for vs in i:F.one(vs)
 labelopts=defaultdict(list);tab={};globalvars=0;placements=0
 for a,b in itertools.product(range(k),repeat=2):
  T=[]
  for seq,labs in paths(k,a,b,totalgap=totalgap):
   if puresym>=0 and (k,k,k)in labs and (a!=puresym or b!=puresym):continue
   p=F.var()
   for lab in labs:labelopts[lab].append(p)
   prof=tuple(profile(seq,x,y)for x,y in pairs)
   T.append((p,seq,prof));globalvars+=1
  tab[a,b]=T
 for lab in itertools.product(range(K),repeat=3):
  if k in lab:F.one(labelopts[lab])
 # One placement when a selected global type is chosen.
 placements_by_type=defaultdict(list);opts=[];nprofile=0
 for i,a in enumerate(w):
  b=w[(i+1)%N];j=(i+1)%N
  v=F.var();local=[(v,(a,))]
  by=[defaultdict(list)for _ in pairs]
  for m,(x,y)in enumerate(pairs):by[m][profile((a,),x,y)].append(v)
  for p,seq,prof in tab[a,b]:
   v=F.var();local.append((v,seq));placements_by_type[p].append(v);F.add(-v,p);placements+=1
   for m,P in enumerate(prof):by[m][P].append(v)
  F.one([v for v,_ in local]);opts.append(local)
  for m,B in enumerate(by):
   ps=[]
   for (z,lo,hi),vs in B.items():
    p=F.var();ps.append(p);F.add(-p,*vs);nprofile+=1
    for d in range(4):
     v=D[i][m][d]
     if d+lo<0 or d+hi>3:F.add(-p,-v)
     else:F.add(-p,-v,D[j][m][d+z])
   F.add(*ps)
 # Triple new-symbol run requires every old symbol between the run
 # and the next/previous new symbol. Inside a pure excursion and
 # the nearest neighboring excursion that gap is exactly a slice of
 # the OLD word. Forbid every placement inside the first incomplete
 # forward/backward coverage intervals.
 purecuts=0
 for i,a in enumerate(w):
  pure=[p for p,seq in opts[i]if any(seq[j:j+3]==(k,k,k)for j in range(len(seq)-2))]
  if not pure:continue
  assert len(pure)==1
  p=pure[0]
  # Forward: old emissions i..j-1 plus first two symbols of new excursion.
  seen=set()
  for d in range(1,N):
   j=(i+d)%N
   seen.add(w[(j-1)%N])
   if len(seen|{w[j],w[(j+1)%N]})==k:break
   F.add(-p,opts[j][0][0]);purecuts+=1
  # Backward: original emissions j..i-1 plus first two at pure site.
  seen={w[i],w[(i+1)%N]}
  for d in range(1,N):
   j=(i-d)%N;seen.add(w[j])
   if len(seen)==k:break
   F.add(-p,opts[j][0][0]);purecuts+=1
 print('pure-run gap constraints',purecuts,flush=True)
 for p,vs in placements_by_type.items():
  F.add(-p,*vs)
  for a,b in itertools.combinations(vs,2):F.add(-a,-b)
 print('global excursion types',globalvars,'placements',placements,'profiles',nprofile,flush=True)
 return F,opts
def go(path,totalgap,ms,puresym):
 w=json.load(open(path));k=max(w)+1;assert check(w,k)==3
 t=time.monotonic();F,opts=gen(w,totalgap,puresym);print(path,'max inner gap symbols',totalgap,'puresym',puresym,'variables',F.n,'clauses',len(F.cl),'build sec',round(time.monotonic()-t,3),flush=True)
 r,M=z3solve(F,[p for P in opts for p,_ in P],ms)
 print('result',r,'total sec',round(time.monotonic()-t,3),flush=True)
 if r==1:
  u=[a for P in opts for p,W in P if p in M for a in W]
  width=check(u,k+1);assert width<=3
  out=f'general-lift-{k}-to-{k+1}-gap{totalgap}-pure{puresym}.json';json.dump(u,open(out,'w'));print('verified',len(u),width,out,flush=True)
if __name__=='__main__':go(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
