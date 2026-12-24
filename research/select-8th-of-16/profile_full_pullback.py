"""One streaming pass. Estimate direct/retained/extra projection fusion;
check each proposed fusion's explicit graph inclusion and budget."""
import os
os.environ['SELECTION_NORMAL_CACHE']='1'
from pullback_branch_cuts import *
from functools import lru_cache
s=open('verify_unconditional_root.py').read()
exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
@lru_cache(maxsize=100000)
def try_map(P,k,Q,j):
 return tuple(maps(P,k,Q,j))
def try_lift(P,k,b,m,N):
 mode,x,y,*z=m
 if mode=='direct':
  side,r=z;D=U=c=0
 else:
  D,U,c,side,r=z
 if r[0]!='node':return
 R=N[tuple(r[1:])]
 if R['rule'][0]!='project':return
 counts['candidate '+mode]+=1
 n=len(P);S=((1<<n)-1)^(D|U);em=list(bits(S))
 Q=induced(P,S);j=k-D.bit_count()
 if mode!='extra':
  u,v=em.index(x),em.index(y)
  Q=add(Q,u,v) if side==0 else add(Q,v,u)
 B=below(Q);n0=len(Q)
 D0=sum(1<<i for i in range(n0) if Q[i].bit_count()>n0-j)
 U0=sum(1<<i for i in range(n0) if B[i].bit_count()>=j)
 S0=((1<<n0)-1)^(D0|U0);em0=list(bits(S0))
 q=induced(Q,S0);j0=j-D0.bit_count()
 T=tuple(R['P']);h=R['k'];_,Dt,Ut,ct,rr=R['rule']
 A,a,v=ref_target(rr,N)
 for f,rev in try_map(q,j0,T,h):
  D1=D|sum(1<<em[i]for i in bits(D0))|sum(1<<em[em0[i]]for i in range(len(q))if (Ut if rev else Dt)>>f[i]&1)
  U1=U|sum(1<<em[i]for i in bits(U0))|sum(1<<em[em0[i]]for i in range(len(q))if (Dt if rev else Ut)>>f[i]&1)
  C=cut(P,D1,U1,k)
  if C is None:continue
  S1,j1,X,Y,c1,q1=C;em1=list(bits(S1))
  if S1>>x&1 and S1>>y&1:
   if mode=='extra':continue
   mode1='retained';u,w=em1.index(x),em1.index(y)
   q1=add(q1,u,w)if side==0 else add(q1,w,u)
  elif eligible(x,y,D1,U1,S1,X,Y):mode1='extra'
  else:continue
  if v<b-c1:continue
  q1,j1=normalize(q1,j1);A1,a1=normalize(A,a)
  if not try_map(q1,j1,A1,a1):continue
  return [mode1,x,y,D1,U1,c1,side,rr]
t=time.monotonic();N={};counts=collections.Counter();uses=collections.Counter();newuses=collections.Counter()
for mode,obj in stream_items(sys.argv[1]):
 if mode!='node':continue
 sid,i,R=obj;P=tuple(R['P']);k=R['k'];b=R['b']
 if R['rule'][0]=='branch':
  for m in R['rule'][1]:
   r=m[-1];counts[m[0]]+=1
   if r[0]=='node':uses[tuple(r[1:])]+=1
   a=try_lift(P,k,b,m,N)
   if a:
    counts['lift '+m[0]]+=1;r=a[-1]
   if r[0]=='node':newuses[tuple(r[1:])]+=1
  N[sid,i]={'P':P,'k':k,'b':b,'rule':['branch']}
 else:
  N[sid,i]=R
  for r in refs(R):
   if r[0]=='node':
    uses[tuple(r[1:])]+=1;newuses[tuple(r[1:])]+=1
 if len(N)%20000==0:
  print(len(N),counts,'removed projects',sum(1 for key in uses if not newuses[key] and N[key]['rule'][0]=='project'),'sec',round(time.monotonic()-t,1),flush=True)
print('finished',len(N),counts,'potential removed projects',sum(1 for key in uses if not newuses[key] and N[key]['rule'][0]=='project'),'sec',round(time.monotonic()-t,1))
