"""Algebraic simplification of alternating interval formulas to accelerate unbounded arithmetic replay."""
from agent_even_square_symbolic import *
def zfast(D,h,l,odd,qpar):
 # CA(L,U,s)=(-1)^L [CA(0,U,s)-CA(0,L,s)].
 # Constant-length one-term intervals are just membership indicators.
 pref=Counter();single=Counter()
 for (lo,hi,s),c in D.items():
  if s==L(m=2,c=-1):s=L(c=-1) # cyclic shift normalization
  if plus(lo,L(c=1))==hi:
   single[plus(lo,s)]+=c
   continue
  sign=(-1)**((lo[0]*odd+lo[1]*qpar+lo[-1])%2)
  pref[hi,s]+=c*sign;pref[lo,s]-=c*sign
 A=[]
 for x,c in clean(single).items():
  v=smt('IN',M,x,h,l);A.append(v if c==1 else smt('-',v)if c==-1 else smt('*',c,v))
 for (U,s),c in clean(pref).items():
  if U==L():continue
  if U==L(m=2):
   v=smt('ite',smt('=',smt('mod',l,2),0),0,smt('ite',smt('=',smt('mod',smt('-',h,s),2),0),1,-1))
  else:v=smt('CA',M,0,U,s,h,l)
  A.append(v if c==1 else smt('-',v)if c==-1 else smt('*',c,v))
 return sum_(A)
def verify(odd,startidx=0,limit=None):
 cases,close=build(odd);N=0;start=time.monotonic();bad=[]
 base=smt('and',smt('>=',M,6 if not odd else 7),smt('=',smt('mod',M,2),odd),smt('<=',0,H),smt('<',H,L(m=2)))
 ans=check(smt('and',base,smt('not',smt('=',zfast(close,H,L(c=1),odd,0),0))))
 print('closure',odd,ans,flush=True)
 if ans!='unsat':bad.append(('closure',ans))
 for idx,(r,ix,off,t,b,lo,hi,D)in enumerate(cases):
  if idx<startidx:continue
  if limit is not None and idx>=limit:break
  cond=smt('and',base,smt('<=',lo,Q),smt('<',Q,hi),smt('=',smt('mod',smt('-',Q,lo),2),off))
  qpar=(lo[0]*odd+lo[-1]+off)%2
  d1=zfast(D,H,L(c=1),odd,qpar);dl=zfast(D,H,ELL,odd,qpar)
  up=[smt('>',smt('+',1,d1),smt('-',L(m=2,c=-1),v))for v in mandatory(t,b,H,L(c=1),True)]
  expr=smt('and',cond,smt('or',smt('<',d1,-1),*up))
  ans=check(expr);N+=1
  if ans!='unsat':bad.append((idx,'singleton',r,ix,off,t,b,ans));print('BAD',bad[-1],flush=True)
  lows=[smt('<',smt('+',dl,v),0)for v in mandatory(t,b,H,ELL)]
  expr=smt('and',cond,smt('<=',2,ELL),smt('<=',ELL,L(m=2,c=-2)),smt('or',*lows))
  ans=check(expr);N+=1
  if ans!='unsat':bad.append((idx,'interval',r,ix,off,t,b,ans));print('BAD',bad[-1],flush=True)
  if idx%10==0:print('fast parity',odd,'case',idx,'of',len(cases),'checks',N,'bad',len(bad),'sec',time.monotonic()-start,flush=True)
 print('FAST FINAL',odd,'checks',N,'bad',bad,'sec',time.monotonic()-start,flush=True)
if __name__=='__main__':
 verify(int(sys.argv[1]),int(sys.argv[2])if len(sys.argv)>2 else 0,int(sys.argv[3])if len(sys.argv)>3 else None)
