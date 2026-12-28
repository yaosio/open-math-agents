"""N=15 from universal near-Latin 12 theorem, local capacity allocation SAT."""
import argparse,ctypes,json,time,itertools,random
from pathlib import Path
from pysat.solvers import Solver
C=itertools.combinations;M=(1<<64)-1
E=list(C(range(16),2));T=list(C(range(16),3));EI={e:i+1 for i,e in enumerate(E)};TI={t:i+121 for i,t in enumerate(T)}
l=ctypes.CDLL(str(Path(__file__).with_name('repair16same.so')));l.init_repair();l.find_repair.argtypes=[ctypes.c_uint64,ctypes.c_uint64,ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int),ctypes.c_int,ctypes.c_uint64]
EM=lambda es:sum(1<<(EI[e]-1) for e in es)
SM=list(C((12,13,14,15),2));SE=EM(SM)
ALLOC=[(a,b,63^(a|b)) for a in range(64) for b in range(64) if not a&b]
assert len(ALLOC)==729
ALL=[]
for g in range(3):
 V=tuple(range(4*g,4*g+4))+(12,13,14,15)
 G=EM(C(V,2));xs=[(TI[t],EM(C(t,2))) for t in C(V,3)];ps=[[] for _ in range(9)]
 def rec(start,used,p):
  ps[len(p)].append((used,p))
  for i in range(start,len(xs)):
   z,em=xs[i]
   if not used&em:rec(i+1,used|em,p+(z,))
 rec(0,0,())
 assert sum(map(len,ps))==231577
 ALL.append((G,ps))

def base(case,ncyc,scyc):
 f={(12,13):1,(13,14):1,(12,14):1,**{(i,15):(scyc>>(i-12))&1 for i in (12,13,14)}}
 if ncyc:f.update({(0,4):1,(4,8):1,(0,8):0})
 for e,b in f.items():yield [EI[e] if b else -EI[e]]
 for a,b,d in T:
  v=[EI[a,b],EI[a,d],EI[b,d]]
  for bits in itertools.product((0,1),repeat=3):
   cyc=bits[0]==bits[2] and bits[1]!=bits[0]
   yield [(-i if k else i) for i,k in zip(v,bits)]+[TI[a,b,d] if cyc else -TI[a,b,d]]
 for i in range(4):
  for j in range(4):
   if not ncyc or i or j:yield [-TI[i,4+j,8+(i^j if case=='xor' else (i+j)%4)]]

def run(case,ncyc,scyc,batch,budget,out,mode,branch):
 r=random.Random(1543);b=(ctypes.c_int*(35*batch))();start=time.monotonic();rounds=0;templates=[];seen=set();status='timeout';hist=[0]*6
 prior={TI[i,4+j,8+(i^j if case=='xor' else (i+j)%4)]-121 for i in range(4) for j in range(4) if not ncyc or i or j}
 packvars={};capvars={};eqvars={};newvar=680;sigs=set()
 def fresh():
  nonlocal newvar
  newvar+=1;return newvar
 def symmetry(s):
  L=lambda i,j:i^j if case=='xor' else(i+j)%4
  P=list(itertools.permutations(range(4)));perms=[]
  for p in P:
   for q in P:
    if ncyc and (p[0] or q[0]):continue
    r=[-1]*4
    f=True
    for i in range(4):
     for j in range(4):
      k=L(i,j);t=L(p[i],q[j])
      if r[k]!=-1 and r[k]!=t:f=False;break
      r[k]=t
     if not f:break
    if f and len(set(r))==4:perms.append((p,q,tuple(r)))
  # Lex order A and then B; keep all autotopisms, but skip duplicate pairs.
  ps=sorted({p for p,q,r in perms})
  qs=sorted({q for p,q,r in perms if p==tuple(range(4))})
  total=0
  for g,pp in [(0,ps),(1,qs)]:
   V=tuple(range(4*g,4*g+4))+(12,13,14,15);es=list(C(V,2))[:-6]
   for p in pp:
    if p==tuple(range(4)):continue
    mp={v:4*g+p[i] for i,v in enumerate(V[:4])};mp.update({v:v for v in V[4:]})
    cur=None
    for e in es:
     x=EI[e];a,b=map(mp.get,e);y=EI[min(a,b),max(a,b)]*(1 if a<b else -1)
     if x==y:continue
     pre=[] if cur is None else [-cur]
     s.add_clause(pre+[-x,y]);total+=1
     if x==-y:break
     z=fresh();s.add_clause(pre+[-x,-y,z]);s.add_clause(pre+[x,y,z]);cur=z;total+=2
  print('Latin autotopisms',len(perms),'lex leaders',len(ps),len(qs),'constraints',total,flush=True)
 def pv(s,pack):
  if pack in packvars:return packvars[pack]
  v=fresh();packvars[pack]=v
  s.add_clause([v,*pack]);return v
 def cap(s,g,k,forbid):
  if not k:return None
  key=(g,k,forbid)
  if key in capvars:return capvars[key]
  choices=[pv(s,p) for em,p in ALL[g][1][k] if not em&forbid]
  if not choices:capvars[key]=0;return 0
  v=fresh();capvars[key]=v
  for w in choices:s.add_clause([-w,v])
  return v
 def allocation(s):
  # Each local pack implies its exact-used-mask capacity bit; monotone propagation
  # gives all larger allowed masks and all smaller packing sizes. 4 is universal.
  vv={(g,k,m):fresh() for g in range(3) for k in range(5,9) for m in range(64)}
  ct=0
  for g in range(3):
   for k in range(5,9):
    for em,ts in ALL[g][1][k]:
     m=sum(1<<i for i,e in enumerate(SM) if em&EM([e]))
     s.add_clause([vv[g,k,m],*ts]);ct+=1
    for m in range(64):
     v=vv[g,k,m]
     if k>5:s.add_clause([-v,vv[g,k-1,m]])
     for b in range(6):
      if not (m>>b&1):s.add_clause([-v,vv[g,k,m|(1<<b)]])
  for a in ALLOC:
   for ks in itertools.product(range(4,9),repeat=3):
    if sum(ks)!=19+ncyc:continue
    s.add_clause([-vv[g,k,a[g]] for g,k in enumerate(ks) if k>4]);ct+=1
  # Strong exact profile rectangle quotient. Baseline sorting permitted for a
  # zero-cycle Latin transversal bank; no additional restrictions for marked cycle.
  if not ncyc:
   d=json.load(open(f'tt3/results/profile16-{scyc}-19.json'))
   assert d['status']=='complete'
   sels=[];uv={}
   for ps in d['reps']:
    z=fresh();sels.append(z)
    for g,p in enumerate(ps):
     key=(g,tuple(p))
     if key not in uv:
      x=fresh();uv[key]=x
      for m,k in enumerate(p):
       if k>=8:continue
       # monotonic closure means testing maximal masks of same capacity suffices
       if any(not(m>>b&1) and p[m|(1<<b)]==k for b in range(6)):continue
       s.add_clause([-x,-vv[g,k+1,m]])
     s.add_clause([-z,uv[key]])
   s.add_clause(sels);print('exact profile rectangles',len(sels),'unique group bounds',len(uv),flush=True)
  print('local failure clauses',ct,'vars',newvar,flush=True)
 def generalized(s,p):
  if mode=='explicit':
   s.add_clause([121+i for i in p]);templates.append(p);return True
  cross=[];local=[[],[],[]]
  for i in p:
   t=T[i];groups={j//4 for j in t if j<12}
   if len(groups)>1:
    if i not in prior:cross.append(i)
   elif groups:local[next(iter(groups))].append(i)
   else:local[0].append(i)
  newused=EM(e for i in cross for e in C(T[i],2))
  ks=tuple(map(len,local));medges=tuple(EM(e for i in ls for e in C(T[i],2))&SE for ls in local)
  if mode=='broad':
   # Assign unused shared edges to the group with most additional feasible
   # local pack shapes, ignoring orientation. Always disjoint.
   medges=list(medges)
   free=SE^(medges[0]|medges[1]|medges[2])
   while free:
    b=free&-free;free^=b
    gain=[]
    for g,k in enumerate(ks):
     forb=(newused&ALL[g][0]) | (SE^(medges[g]|b))
     gain.append(sum(bool(em&b) and not em&forb for em,p in ALL[g][1][k]))
    g=max(range(3),key=lambda i:gain[i]);medges[g]|=b
   medges=tuple(medges)
  key=(tuple(cross),ks,medges)
  if key in sigs:return False
  sigs.add(key);cl=[]
  for i in cross:
   a,b,c=T[i]
   if a<12 and b<12 and c>=12 and a//4!=b//4:
    x,y=EI[a,c],EI[b,c];key=(x,y)
    if key not in eqvars:
     z=fresh();eqvars[key]=z
     s.add_clause([z,-x,-y]);s.add_clause([z,x,y])
    # Same-side repair is independent of the unknown cross-edge direction.
    cl.append(-eqvars[key])
   else:cl.append(121+i)
  for g,k in enumerate(ks):
   forb=(newused&ALL[g][0]) | (SE^medges[g])
   v=cap(s,g,k,forb)
   assert v!=0
   if v is not None:cl.append(-v)
  s.add_clause(cl);templates.append(p);return True
 def save(st):Path(out).write_text(json.dumps({'case':case,'ncyc':ncyc,'scyc':scyc,'mode':mode,'branch':branch,'status':st,'templates':templates,'repair_hist':hist},separators=(',',':')))
 with Solver(name='cadical195',bootstrap_with=list(base(case,ncyc,scyc))) as s:
  symmetry(s)
  ds=[];ss=[]
  for v in range(12):
   bits=[EI[v,j] for j in (12,13,14)]
   a=fresh();d=fresh();ds.append(a);ss.append(d)
   for x in bits:s.add_clause([-a,x]);s.add_clause([-d,-x])
   s.add_clause([a,*[-x for x in bits]]);s.add_clause([d,*bits])
  for a in ds:s.add_clause([-a])
  if mode in ('capacity','explicit','broad'):allocation(s)
  if mode=='broad' and not ncyc:
   # By exact local baseline table, at least two groups have baseline <=5.
   # Permute groups to put both first; zero-cycle Latin form remains normalizable.
   for g in (0,1):
    for em,ts in ALL[g][1][6]:
     if not em&SE:s.add_clause(list(ts))
  if Path(out).exists():
   for p in json.load(open(out))['templates']:p=tuple(p);seen.add(p);generalized(s,p)
  while time.monotonic()-start<budget:
   if not s.solve():status='UNSAT';break
   m=s.get_model();v=sum((m[i]>0)<<i for i in range(120))
   for rr in (1,2,3,4):
    n=l.find_repair(v&M,v>>64,int(case=='plus'),ncyc,rr,b,batch,r.getrandbits(64))
    if n>0:hist[rr]+=1;break
    assert n>=0
   if not n:
    print('RESTRICTED MISS',case,ncyc,scyc,v,flush=True);status='miss';Path(out+'.miss').write_text(str(v)+'\n');break
   add=0
   for j in range(n):
    p=tuple(sorted(b[35*j:35*(j+1)]));assert len(set(p))==35 and all(m[120+k]<0 for k in p)
    edges=[e for k in p for e in C(T[k],2)];assert len(set(edges))==105
    if p in seen:continue
    seen.add(p);add+=generalized(s,p)
   assert add
   rounds+=1
   if rounds%100==0:
    print(case,ncyc,scyc,rounds,len(templates),newvar,round(time.monotonic()-start,2),hist,s.accum_stats(),flush=True);save('partial')
  print('FINAL',case,ncyc,scyc,status,rounds,len(templates),time.monotonic()-start,hist,s.accum_stats(),flush=True);save(status)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('case',choices=['xor','plus']);p.add_argument('ncyc',type=int,choices=[0,1]);p.add_argument('scyc',type=int,choices=list(range(8)));p.add_argument('--batch',type=int,default=8);p.add_argument('--budget',type=int,default=120);p.add_argument('--out',required=True);p.add_argument('--mode',choices=['capacity','plain','explicit','broad'],default='capacity');p.add_argument('--branch',type=int,default=-1);a=p.parse_args();run(a.case,a.ncyc,a.scyc,a.batch,a.budget,a.out,a.mode,a.branch)
