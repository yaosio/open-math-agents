"""Eliminate support-tracking DFA from all-order interval safety checks.
In bounded-stage marker languages each mandatory obligation is a
distinct required symbol, and each self-loop fulfills at most one.
For a fixed cut-stage, mandatory marker transitions have fixed shifts.
Each obligation can be fulfilled independently at any allowed loop
stage (before/after or either side of cut). Choose minimum 0/1 cost.
This is exact; no 2^K masks, shortest-path graph or word enumeration.
"""
from marker_language_overlap import Language
from weighted_dfa_safety import minimum as old_min
from agent_square_orbit_automata import DFA
import time
INF=1<<30
def minimum(A,I,q,cuts):
 k=A.k;I=set(I);best=INF
 for c in cuts:
  fixed=0;cost=[INF]*A.full.bit_length()
  for i,move in enumerate(A.move):
   shifts=(q+1,)if i<c else(q,)if i>c else(q,q+1)
   for a,(j,bits)in move.items():
    if j==i:
     assert bits and bits&(bits-1)==0
     cost[bits.bit_length()-1]=min(cost[bits.bit_length()-1],min(int((a+d)%k in I)for d in shifts))
    else:
     assert j==i+1 and not bits
     fixed+=int((a+q+(i<c))%k in I)
  best=min(best,fixed+sum(cost))
 return best
def w_constraints(k,beta,t,b):
 A=Language(k,beta,'W'+str(t>>1)+str(t&1))
 def mi(I):
  return minimum(A,I,0,[3])if b else min(minimum(A,I,0,[0,1,2]),minimum(A,I,-1,[4]))
 caps=tuple(mi(set(range(k))-{a})for a in range(k))
 low=tuple(l-mi({(h+j)%k for j in range(l)})for l in range(2,k-1)for h in range(k))
 return caps,low
def check(k):
 from agent_even_square_formula import trace
 start=time.monotonic();beta=k//2-2;Z=trace(k)
 C={(t,b):w_constraints(k,beta,t,b)for t in range(4)for b in (0,1)}
 for (q,t,b),z in Z.items():
  z=tuple(z[(h+q)%k]for h in range(k));caps,low=C[t,b]
  assert min(z)>=0 and sum(z)==k and all(x<=u for x,u in zip(z,caps))
  for i,(l,h)in enumerate((l,h)for l in range(2,k-1)for h in range(k)):
   assert sum(z[(h+j)%k]for j in range(l))>=low[i]
 print('all-length exact stage-safety',k,'segments',len(Z),'sec',round(time.monotonic()-start,3),flush=True)
if __name__=='__main__':
 from weighted_dfa_safety import constraints
 for k,beta in ((6,1),(7,1),(7,2),(8,2),(10,3)):
  for t in range(4):
   for b in (0,1):assert w_constraints(k,beta,t,b)==constraints(k,beta,t,b),(k,t,b)
  print('Exact equality to support DFA',k,beta,flush=True)
 for k in (12,14,16,20,30,42,64):check(k)
