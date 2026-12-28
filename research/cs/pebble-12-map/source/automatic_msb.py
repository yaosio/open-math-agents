# Distinct hypothesis class: MSB-first DFA, with leading-zero invariance.
# Reverse the candidate to an NFA and determinize to invoke exact LSB verifier.
import sys,json,time
from automatic_cegis import Synth,verify
def reverse(T,F):
 n=len(T)
 R=[ [sum(1<<j for j in range(n) if T[j][s]==i) for s in range(4)] for i in range(n)]
 start=sum(1<<i for i in range(n) if F[i])
 Q=[start];lookup={start:0};D=[];A=[]
 for q in Q:
  A.append(bool(q&1));row=[]
  for s in range(4):
   v=0
   for i in range(n):
    if q>>i&1:v|=R[i][s]
   if v not in lookup:lookup[v]=len(Q);Q.append(v)
   row.append(lookup[v])
  D.append(row)
 return D,A
def run(n,prior,secs):
 s=Synth(n,True,True);t=time.perf_counter()
 for a in sorted(prior):
  if a[0]!='eq':s.add(a) # leading-zero invariance enforced at initial state
 i=0
 while time.perf_counter()-t<secs and i<1000:
  ok,T,F=s.model()
  if ok is not True:
   print(n,'UNSAT' if ok is False else 'budget',i,'rounds',time.perf_counter()-t,flush=True);break
  d,f=reverse(T,F);ce=verify(d,f)
  if ce is None:print('VERIFIED MSB DFA',n,T,F,'reverse subsets',len(d),flush=True);break
  s.add(ce);i+=1
  if i%50==0:print(n,'round',i,'seconds',time.perf_counter()-t,'reverse subsets',len(d),flush=True)
 else:print(n,'CAP',i,time.perf_counter()-t,flush=True)
 ret=list(s.constraints);s.close();return ret
if __name__=='__main__':
 D=json.load(open('pebble-12-map/nfa_constraints.json'))
 prior=[tuple([r[0]]+[tuple(w) for w in r[1:]]) for r in D]
 for n in range(5,11):
  prior=run(n,prior,12)
 with open('pebble-12-map/msb_constraints.json','w') as f:json.dump(prior,f)
