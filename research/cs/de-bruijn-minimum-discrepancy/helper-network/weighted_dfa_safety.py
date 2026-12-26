"""Exact universal interval safety of twisted phases of regular word families.

For a cut w=P S recognized by DFA, F^|P|(w) translated q is
translate_q(S) translate_(q+1)(P). For any letter set I, its count is
the sum of 0/1 edge weights along P (shift q+1) and S (shift q).
For each possible DFA cut state, prefix and suffix minima can be
computed independently by 0-1 shortest paths. Minimum over states of
the permitted segment is exact, without enumerating lengths or tails.
"""
from collections import deque
from agent_square_orbit_automata import DFA
INF=1<<30
def dist(D,mask,rev=False):
 edges={s:[]for s in D.states}
 for s,move in D.move.items():
  for a,t in move.items():
   w=(mask>>a)&1
   if rev:edges[t].append((s,w))
   else:edges[s].append((t,w))
 origins=D.accept if rev else [D.start]
 d={s:INF for s in D.states};Q=deque()
 for s in origins:d[s]=0;Q.append(s)
 while Q:
  s=Q.popleft()
  for t,w in edges[s]:
   n=d[s]+w
   if n<d[t]:
    d[t]=n
    if w:Q.append(t)
    else:Q.appendleft(t)
 return d
def cat(s):
 if s[0]=='prefix':return 0
 if s[0]=='end':return 2
 return s[1]
def minimum(D,I,q,cats):
 k=D.k;I=set(I);mp=sum(1<<a for a in range(k)if (a+q+1)%k in I);ms=sum(1<<a for a in range(k)if (a+q)%k in I)
 P=dist(D,mp);S=dist(D,ms,True)
 return min((P[s]+S[s]for s in D.states if cat(s)in cats),default=INF)
def constraints(k,beta,t,b):
 return constraints_for_dfa(DFA(k,beta,'W'+str(t>>1)+str(t&1)),b)
def constraints_for_dfa(D,b):
 k=D.k
 def mi(I):
  if b:return minimum(D,I,0,{1})
  return min(minimum(D,I,0,{0}),minimum(D,I,-1,{2}))
 caps=[mi(set(range(k))-{a})for a in range(k)]
 low=[l-mi(tuple((h+j)%k for j in range(l)))for l in range(2,k-1)for h in range(k)]
 return tuple(caps),tuple(low)
def check_data():
 import json
 data=json.load(open('agent-generic-sparse-square.json'))
 for d in data:
  k,beta=d['K'],d['beta'];C={(t,b):constraints(k,beta,t,b)for t in range(4)for b in (0,1)}
  for q,t,b,z in d['path']:
   z=[z[(a+q)%k]for a in range(k)];caps,low=C[t,b]
   assert all(0<=x<=u for x,u in zip(z,caps))and sum(z)==k
   for i,(l,h)in enumerate((l,h)for l in range(2,k-1)for h in range(k)):
    assert sum(z[(h+j)%k]for j in range(l))>=low[i],(k,t,b,q,z,l,h,low[i])
  print(k,beta,'all-length weighted-DFA safety checked',len(d['path']),'segment states',flush=True)
if __name__=='__main__':check_data()
