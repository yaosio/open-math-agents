"""Try order-three discrepancy-preserving alphabet extension by
inserting explicitly partitioned cycles at old pair visits.
Exact SAT for this restricted class; failure is not a theorem
about arbitrary extensions or the original conjecture.
"""
import json,sys,time,itertools,ctypes as C
from collections import defaultdict
def check(w,K):
 N=K**3
 assert len(w)==N and len({(w[i],w[(i+1)%N],w[(i+2)%N])for i in range(N)})==N
 h=[0]*K;lo=[[0]*K for _ in h];hi=[[0]*K for _ in h]
 for a in w:
  h[a]+=1
  for b in range(K):
   d=h[a]-h[b]
   lo[a][b]=min(lo[a][b],d);hi[a][b]=max(hi[a][b],d)
   lo[b][a]=min(lo[b][a],-d);hi[b][a]=max(hi[b][a],-d)
 assert all(x==K*K for x in h)
 return max(hi[a][b]-lo[a][b]for a in range(K)for b in range(K))
def options(a,b,X,s):
 # Flag (old pair primary, auxiliary letter cycle), emitted letters.
 # Special aa excursion: aaXXX, consumes aaX,aXX,XXX,XXa,Xaa.
 # Remaining aXa,XaX form a fragment 2-cycle.
 out=[(False,None,(a,))]
 if a==b==s:
  out.append((True,None,(a,a,X,X,X,a)))
  return out
 out.append((True,None,(a,b,X,a)))
 # Insert at bX and Xa vertices of the primary 3-cycle.
 for side,t in [(0,b),(1,a)]:
  if t==s:loop=(t,X) if side==0 else (X,t)
  else:loop=(t,X,X) if side==0 else (X,t,X)
  seq=((a,)+loop+(b,X,a)) if side==0 else ((a,b)+loop+(X,a))
  out.append((True,t,seq))
 return out
class CNF:
 def __init__(self):self.n=0;self.cl=[]
 def var(self):self.n+=1;return self.n
 def add(self,*xs):self.cl.append(xs)
 def one(self,vs):
  self.add(*vs)
  for a,b in itertools.combinations(vs,2):self.add(-a,-b)
def gen(w,s):
 k=max(w)+1;K=k+1;N=len(w)
 pairs=list(itertools.combinations(range(K),2));M=len(pairs);F=CNF()
 D=[[[F.var()for _ in range(4)]for p in pairs]for i in range(N)]
 for i in D:
  for vs in i:F.one(vs)
 prim=defaultdict(list);aux=defaultdict(list);opts=[]
 for i,a in enumerate(w):
  b=w[(i+1)%N];local=[]
  for chosen,t,seq in options(a,b,k,s):
   profiles=[];bad=False
   for x,y in pairs:
    z=0;lo=0;hi=0
    for c in seq:
     z+=(c==x)-(c==y);lo=min(lo,z);hi=max(hi,z)
    if hi-lo>3:bad=True;break
    profiles.append((z,lo,hi))
   if bad:continue
   p=F.var();local.append((p,seq))
   if chosen:prim[a,b].append(p)
   if t is not None:aux[t].append(p)
   j=(i+1)%N
   for m,(z,lo,hi) in enumerate(profiles):
    for d in range(4):
     v=D[i][m][d]
     if d+lo<0 or d+hi>3:F.add(-p,-v)
     else:F.add(-p,-v,D[j][m][d+z])
  F.one([p for p,_ in local]);opts.append(local)
 for a,b in itertools.product(range(k),repeat=2):F.one(prim[a,b])
 for t in range(k):F.one(aux[t])
 return F,opts
def z3solve(F,watch,ms):
 Z=C.CDLL('libz3.so.4');P=C.c_void_p;I=C.c_int;U=C.c_uint;B=C.c_bool;S=C.c_char_p
 def api(n,res,*args):
  f=getattr(Z,'Z3_'+n);f.restype=res;f.argtypes=list(args);return f
 cfg=api('mk_config',P)();api('set_param_value',None,P,S,S)(cfg,b'timeout',str(ms).encode())
 ctx=api('mk_context',P,P)(cfg);api('del_config',None,P)(cfg)
 tac=api('mk_tactic',P,P,S)(ctx,b'sat');api('tactic_inc_ref',None,P,P)(ctx,tac)
 sol=api('mk_solver_from_tactic',P,P,P)(ctx,tac);api('solver_inc_ref',None,P,P)(ctx,sol)
 sort=api('mk_bool_sort',P,P)(ctx)
 sym=api('mk_int_symbol',P,P,I);mk=api('mk_const',P,P,P,P);neg=api('mk_not',P,P,P);OR=api('mk_or',P,P,U,C.POINTER(P));add=api('solver_assert',None,P,P,P)
 X=[None]+[mk(ctx,sym(ctx,i),sort)for i in range(1,F.n+1)]
 Xn=[None]+[neg(ctx,a)for a in X[1:]]
 for cl in F.cl:
  arr=[X[a]if a>0 else Xn[-a]for a in cl]
  add(ctx,sol,OR(ctx,len(arr),(P*len(arr))(*arr)))
 res=api('solver_check',I,P,P)(ctx,sol)
 out=set()
 if res==1:
  model=api('solver_get_model',P,P,P)(ctx,sol);api('model_inc_ref',None,P,P)(ctx,model)
  ev=api('model_eval',B,P,P,P,B,C.POINTER(P));boolval=api('get_bool_value',I,P,P)
  for i in watch:
   v=P();assert ev(ctx,model,X[i],True,C.byref(v))
   if boolval(ctx,v)==1:out.add(i)
  api('model_dec_ref',None,P,P)(ctx,model)
 elif res==0:
  print('reason',api('solver_get_reason_unknown',S,P,P)(ctx,sol),flush=True)
 api('solver_dec_ref',None,P,P)(ctx,sol);api('tactic_dec_ref',None,P,P)(ctx,tac);api('del_context',None,P)(ctx)
 return res,out
def go(path,s,ms):
 w=json.load(open(path));k=max(w)+1;assert check(w,k)==3
 t=time.monotonic();F,opts=gen(w,s);print(path,'special',s,'variables',F.n,'clauses',len(F.cl),'build sec',round(time.monotonic()-t,3),flush=True)
 r,M=z3solve(F,[p for P in opts for p,_ in P],ms)
 print('result',r,'total sec',round(time.monotonic()-t,3),flush=True)
 if r==1:
  u=[a for P in opts for p,W in P if p in M for a in W]
  width=check(u,k+1);assert width<=3
  out=f'lift-{k}-to-{k+1}-special-{s}.json';json.dump(u,open(out,'w'));print('verified',len(u),width,out,flush=True)
if __name__=='__main__':go(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
