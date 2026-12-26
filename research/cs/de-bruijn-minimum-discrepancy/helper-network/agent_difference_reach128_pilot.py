from agent_difference_lp_audit import *
from agent_uniform_contact import direct
from agent_contact_metric_fast import solve
import subprocess,sys,time
P={9:[[12,16,10,13],[11,13,11,13],[12,13,12,13],[13,13,13,13],[12,15,11,14]],
   10:[[14,18,11,15],[12,15,12,15],[13,15,13,15],[15,15,15,15],[13,17,12,14]]}
def make(k,w):return [0]+w+([3*k//2]if k%2==0 else[])+[3*k-x for x in w[::-1]]
if __name__=='__main__':
 k=int(sys.argv[1]);cap=int(sys.argv[2])if len(sys.argv)>2 else 10000000
 seen=set();tests=[]
 for w in P[k]:
  v=make(k,w)
  if not all(v[(a+b)%k]<=v[a]+v[b]for a in range(k)for b in range(k)):continue
  key=tuple(map(tuple,bounds(v,k)[0]))
  if key in seen:continue
  seen.add(key);h,V,E=exact_graph(k,v,True);root=V.get(((0,)*k,0,0))
  if root is None:continue
  inp=f'{k} {len(V)} {len(E)} {root}\n'+''.join(f'{V[s]} {V[t]} {l}\n'for s,t,l in E)
  for mode,seed in [(3,0),(3,11),(3,97),(0,11)]:
   line,ans=subprocess.check_output(['/tmp/agent_difference_reach128',str(mode),str(cap),str(seed)],input=inp,text=True).splitlines()
   rec={'v':v,'h':h,'arcs':len(E),'mode':mode,'seed':seed,'line':line};tests.append(rec);print(k,v,h,len(E),mode,seed,line,flush=True)
   if line.startswith('FOUND'):
    W=[E[int(i)][0][1]for i in ans.split()];rec['W']=W;r=direct(W,k,3)
    print('uniform metric', {a:b for a,b in r.items()if a not in ('d','S','ct')},flush=True);rec['direct']=r
    if 'S'not in r:
     r=solve(W,k,3,cap=3);print('joint contact',{a:b for a,b in r.items()if a not in ('d','S','ct')},flush=True);rec['joint']=r
    if 'S'in r:
     json.dump({'k':k,'n':3,'W':W,'d':r['d'],'contacts':r['ct'],'S':r['S']},open(f'agent-difference-reach-{k}-witness.json','w'))
     json.dump(tests,open(f'agent-difference-reach-{k}-pilot.json','w'));raise SystemExit
   if line.startswith('UNSAT'):break
  json.dump(tests,open(f'agent-difference-reach-{k}-pilot.json','w'))
