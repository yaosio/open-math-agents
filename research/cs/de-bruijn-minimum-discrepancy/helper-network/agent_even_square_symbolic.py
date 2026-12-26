"""Presburger reduction of all-even square buffer formulas.
No alphabet-size or word-length bound. Uses exact Z3 LIA+mod2 queries.
"""
import ctypes,ctypes.util,time,sys
from collections import Counter
from functools import lru_cache
# Linear expression helper represented as (m,q,h,l,const) coefficients; only m,q used for bounds.
def L(m=0,q=0,h=0,l=0,c=0):return (m,q,h,l,c)
M=L(m=1);Q=L(q=1);H=L(h=1);ELL=L(l=1)
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def fmt(x):
 if isinstance(x,str):return x
 if isinstance(x,int):return str(x)if x>=0 else f'(- {-x})'
 A=[]
 for c,v in zip(x[:4],('m','q','h','l')):
  if c==1:A.append(v)
  elif c==-1:A.append(f'(- {v})')
  elif c:A.append(f'(* {fmt(c)} {v})')
 if x[-1]:A.append(fmt(x[-1]))
 return '0'if not A else A[0]if len(A)==1 else '(+ '+' '.join(A)+')'
def smt(op,*xs):return '('+op+' '+' '.join(fmt(x)for x in xs)+')'
def sum_(xs):return '0'if not xs else xs[0]if len(xs)==1 else smt('+',*xs)
def blocks(odd):
 B=[(L(c=0),L(c=1),'1010',0),(L(c=1),L(c=2),'1101'if odd else'1100',0),
 (L(c=2),L(m=1,c=-2),'1000',odd),(L(m=1,c=-2),L(m=1,c=-1),'1001',0),
 (L(m=1,c=-1),M,'1010'if odd else'1011',0)]
 if odd:B += [(M,L(m=2,c=-2),'0001',1),(L(m=2,c=-2),L(m=2,c=-1),'0100',0),(L(m=2,c=-1),L(m=2),'0001',0)]
 else:B += [(M,L(m=2),'0001',0)]
 return B
def step(t,s):
 # transfers encoded as (type, sign), and exact tag after i then j.
 out=[];bit=int(s[t%2])
 if bit:out.append((0,1 if not t&2 else -1));t^=2
 mid=t;bit=int(s[2+t//2])
 if bit:out.append((1,1 if not t&1 else -1));t^=1
 return t,mid,out
def term_add(D,l,u,x,sgn):
 # basis vector changes e_(q+m-1) - e_(q+2m-1) (i)
 # or e_(q+m-1) - e_(q+1) (j). Repeating blocks alternate sign.
 D[l,u,L(m=1,c=-1)]+=sgn
 D[l,u,L(m=2,c=-1)if x==0 else L(c=1)]-=sgn
def clean(D):return Counter({x:s for x,s in D.items()if s})
def zterms(D,h,l):
 A=[]
 for (lo,hi,shift),c in sorted(clean(D).items()):
  v=smt('CA',M,lo,hi,shift,h,l)
  A.append(v if c==1 else smt('-',v)if c==-1 else smt('*',c,v))
 return sum_(A)
def build(odd):
 B=blocks(odd);D=Counter();t=0;cases=[];starts=[]
 for r in range(4):
  starts.append(t)
  for ix,(lo,hi,s,par)in enumerate(B):
   t1,tm,out=step(t,s)
   repeat=s in ('1000','0001') and plus(lo,L(c=1))!=hi
   assert repeat or plus(lo,L(c=1))==hi
   # Current block prefix q. For repetitions only the active pair
   # toggles, exact transfer signs alternate.
   partial=D.copy()
   for x,sgn in out:term_add(partial,lo,Q,x,sgn)
   for off in (0,1)if repeat else (0,):
    cur=t if not off else t1
    _,mid,oo=step(cur,s)
    for b in (0,1):
     terms=partial.copy()
     if b:
      for x,sgn in oo:
       if x==0:term_add(terms,Q,plus(Q,L(c=1)),x,sgn)
     cases.append((r,ix,off,cur if not b else mid,b,lo,hi,clean(terms)))
   for x,sgn in out:term_add(D,lo,hi,x,sgn)
   t=t1 if (par if repeat else 1)else t
 assert t==0 and len(set(starts))==4
 return cases,clean(D)
# Use Z3 eval SMTLIB directly from installed libz3, no Python package.
z3=ctypes.CDLL(ctypes.util.find_library('z3'))
z3.Z3_mk_config.restype=ctypes.c_void_p
z3.Z3_mk_context.argtypes=[ctypes.c_void_p];z3.Z3_mk_context.restype=ctypes.c_void_p
z3.Z3_del_config.argtypes=[ctypes.c_void_p]
z3.Z3_del_context.argtypes=[ctypes.c_void_p]
z3.Z3_eval_smtlib2_string.argtypes=[ctypes.c_void_p,ctypes.c_char_p];z3.Z3_eval_smtlib2_string.restype=ctypes.c_char_p
cfg=z3.Z3_mk_config();ctx=z3.Z3_mk_context(cfg);z3.Z3_del_config(cfg)
BASE='''(set-option :timeout 10000)
(set-logic QF_LIA)
(declare-const m Int)(declare-const q Int)(declare-const h Int)(declare-const l Int)
(define-fun mx ((x Int)(y Int)) Int (ite (> x y) x y))
(define-fun mn ((x Int)(y Int)) Int (ite (< x y) x y))
(define-fun CNT ((L Int)(U Int)(A Int)(B Int)) Int (mx 0 (- (mn U B) (mx L A))))
(define-fun ALT ((L Int)(U Int)(A Int)(B Int)) Int
 (ite (= (mod (CNT L U A B) 2) 0) 0
  (ite (= (mod (- (mx L A) L) 2) 0) 1 (- 1))))
(define-fun CC ((m Int)(L Int)(U Int)(s Int)(h Int)(l Int)) Int
 (+ (CNT L U (- h s (* 2 m)) (- (+ h l) s (* 2 m)))
    (CNT L U (- h s) (- (+ h l) s))
    (CNT L U (+ (- h s) (* 2 m)) (+ (- (+ h l) s) (* 2 m)))))
(define-fun CA ((m Int)(L Int)(U Int)(s Int)(h Int)(l Int)) Int
 (+ (ALT L U (- h s (* 2 m)) (- (+ h l) s (* 2 m)))
    (ALT L U (- h s) (- (+ h l) s))
    (ALT L U (+ (- h s) (* 2 m)) (+ (- (+ h l) s) (* 2 m)))))
(define-fun IN ((m Int)(x Int)(h Int)(l Int)) Int
 (CC m x (+ x 1) 0 h l))
'''
def check(expr,timeout=10000):
 # Single context repeatedly push/pop; declarations and definitions remain.
 cmd=f'(push)(set-option :timeout {timeout})(assert {expr})(check-sat)(pop)'
 return z3.Z3_eval_smtlib2_string(ctx,cmd.encode()).decode().strip()
ret=z3.Z3_eval_smtlib2_string(ctx,BASE.encode()).decode();assert not ret,ret

def opts(t,b):
 a=L(m=2,c=-5);C=L(m=2,c=-2);beta=L(m=1,c=-2)
 raw=(L(m=2,c=-4),L(c=0),C if t&2 else beta,L(c=0)if t&1 else beta,beta)
 cats=[
 (0,((0,),)*5,(0,)),
 (0,((1,),)+((0,),)*4,(0,)),
 (0,((1,),(1,),(0,),(0,),(0,)),(0,1)),
 (-1,((1,),(1,),(1,),(1,),(0,1)),(0,1)),
 ]
 if b:cats=[(0,((1,),(1,),(1,),(0,),(0,)),(0,1))]
 return a,beta,raw,cats

def mandatory(t,b,h,l,upper=False):
 a,beta,raw,cats=opts(t,b);ans=[]
 for dq,shifts,ordinary in cats:
  A=[]
  for x,ds in zip(raw,shifts):
   V=[smt('IN',M,plus(plus(x,Q),L(c=dq+s)),h,l)for s in ds]
   if len(V)==1:A+=V
   elif upper:A.append(sum_(V)) # options distinct, singleton can meet at most one
   else:A.append(smt('ite',smt('=',sum_(V),len(V)),1,0))
  if upper:
   for s in ordinary:
    v=smt('CC',M,1,plus(a,L(c=1)),plus(Q,L(c=dq+s)),h,l)
    w=smt('IN',M,plus(plus(beta,Q),L(c=dq+s)),h,l)
    A.append(smt('-',v,w))
  else:
   # both options lie in cyclic interval iff the lower possible shifted
   # symbol lies in its length-(l-1) prefix. For one option use l.
   shift=plus(Q,L(c=dq+ordinary[0]));le=plus(l,L(c=1-len(ordinary)))
   v=smt('CC',M,1,plus(a,L(c=1)),shift,h,le)
   w=smt('IN',M,plus(beta,shift),h,le)
   A.append(smt('-',v,w))
  ans.append(sum_(A))
 return ans

def verify(odd,limit=None):
 cases,close=build(odd);N=0;start=time.monotonic();bad=[]
 # Verify round-total closure at every absolute symbol h.
 base=smt('and',smt('>=',M,6 if not odd else 7),smt('=',smt('mod',M,2),odd),smt('<=',0,H),smt('<',H,L(m=2)))
 ans=check(smt('and',base,smt('not',smt('=',zterms(close,H,L(c=1)),0))))
 print('closure',odd,ans,flush=True)
 if ans!='unsat':bad.append(('closure',ans))
 for idx,(r,ix,off,t,b,lo,hi,D)in enumerate(cases):
  if limit is not None and idx>=limit:break
  cond=smt('and',base,smt('<=',lo,Q),smt('<',Q,hi),smt('=',smt('mod',smt('-',Q,lo),2),off))
  d1=zterms(D,H,L(c=1));dl=zterms(D,H,ELL)
  # singleton lower and upper (N_mand=a+4=2m-1).
  up=[smt('>',smt('+',1,d1),smt('-',L(m=2,c=-1),v))for v in mandatory(t,b,H,L(c=1),True)]
  expr=smt('and',cond,smt('or',smt('<',d1,-1),*up))
  ans=check(expr);N+=1
  if ans!='unsat':bad.append((idx,'singleton',r,ix,off,t,b,ans));print('BAD',bad[-1],flush=True)
  lows=[smt('<',smt('+',dl,v),0)for v in mandatory(t,b,H,ELL)]
  expr=smt('and',cond,smt('<=',2,ELL),smt('<=',ELL,L(m=2,c=-2)),smt('or',*lows))
  ans=check(expr);N+=1
  if ans!='unsat':bad.append((idx,'interval',r,ix,off,t,b,ans));print('BAD',bad[-1],flush=True)
  if idx%10==0:print('parity',odd,'case',idx,'of',len(cases),'checks',N,'bad',len(bad),'sec',time.monotonic()-start,flush=True)
 print('FINAL',odd,'checks',N,'bad',bad,'sec',time.monotonic()-start,flush=True)
 return bad
if __name__=='__main__':
 for odd in (0,1):verify(odd,int(sys.argv[1])if len(sys.argv)>1 else None)
