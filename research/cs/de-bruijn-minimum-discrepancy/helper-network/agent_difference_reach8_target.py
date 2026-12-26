"""Bounded restart pilot on denser k8 averaged metrics, using exact
metric/contact presolver filters. No claim from solver failure.
"""
from agent_difference_lp_audit import *
from agent_contact_metric_fast import solve
import subprocess,time,sys
from math import gcd
from collections import defaultdict
def contact_gcd(W,k=8):
 # Metric-independent necessary contact pair equation, and cyclic
 # symmetry: any possible shift difference r is applicable to all
 # translated cycles as a potential edge. Hence gcd must be one.
 L=len(W);P=[];C=[0]*k;Q=defaultdict(list)
 for t,a in enumerate(W):
  P.append(C[:]);Q[(W[(t+1)%L]-a)%k].append(t);C[a]+=1
 g=k
 for group in Q.values():
  for t in group:
   for u in group:
    r=(W[t]-W[u])%k
    if r and P[t][0]-P[t][r]-P[u][-r%k]+P[u][0]==3:g=gcd(g,r)
    if g==1:return 1
 return g
P=[[10,12,10],[10,10,11],[11,10,13],[12,9,14],[12,11,10],[11,12,13],[10,11,13],[11,13,10]]
if __name__=='__main__':
 k=8;seen=set();tests=[];cands=set()
 cap=int(sys.argv[1])if len(sys.argv)>1 else 15000000
 for w in P:
  v=[0]+w+[12]+[24-x for x in w[::-1]]
  if not all(v[(a+b)%k]<=v[a]+v[b]for a in range(k)for b in range(k)):continue
  key=tuple(map(tuple,bounds(v,k)[0]))
  if key in seen:continue
  seen.add(key);h,V,E=exact_graph(k,v,True);root=V.get(((0,)*k,0,0))
  if root is None:continue
  inp=f'{k} {len(V)} {len(E)} {root}\n'+''.join(f'{V[s]} {V[t]} {l}\n'for s,t,l in E)
  for seed in (101,202,303):
   line,ans=subprocess.check_output(['/tmp/agent_difference_reach8','0',str(cap),str(seed)],input=inp,text=True).splitlines()
   rec={'v':v,'h':h,'arcs':len(E),'seed':seed,'line':line};tests.append(rec)
   print(v,seed,line,flush=True)
   if line.startswith('FOUND'):
    W=[E[int(i)][0][1]for i in ans.split()];rec['W']=W
    if tuple(W) in cands:continue
    cands.add(tuple(W));g=contact_gcd(W);rec['potential contact gcd']=g
    if g!=1:print('gcd fails',g,flush=True);continue
    r=solve(W,k,3,cap=3);rec['contact solve']=r
    print('contacts',{a:b for a,b in r.items()if a not in ('d','S','ct')},flush=True)
    if 'S'in r:
     json.dump({'k':k,'n':3,'W':W,'d':r['d'],'contacts':r['ct'],'S':r['S']},open('agent-difference-reach-8-witness.json','w'))
     json.dump(tests,open('agent-difference-reach-8-target.json','w'));raise SystemExit
   if line.startswith('UNSAT'):break
  json.dump(tests,open('agent-difference-reach-8-target.json','w'))
