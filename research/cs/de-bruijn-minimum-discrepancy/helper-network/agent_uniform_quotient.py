from agent_uniform_metric_graph import *
from agent_uniform_contact import direct
import subprocess,sys,json
def quotient(v,d=None):
 k=len(v);h,V,E,P=graph(v,d);assert len(P)==len(V)
 T=dict(P);ids={};phase={};rep=[]
 for s,i in sorted(V.items(),key=lambda q:q[1]):
  if s in ids:continue
  rep.append(s);j=len(rep)-1;a=s
  for p in range(k):
   assert a not in ids;ids[a]=j;phase[a]=p;a=T[a]
  assert a==s
 root=((0,)*k,0,0);arcs=sorted({(ids[s],ids[t],l,(phase[t]-phase[s])%k)for s,t,l in E})
 # All nonzero quotient arcs lift to k original arcs.
 assert len(E)==sum(k if l else 1 for s,t,l,w in arcs)
 return h,len(V),len(E),rep,arcs,ids[root],phase[root]
P={8:[[3,0,1,1,1,1,1,1]],
   9:[[3,0,1,1,1,1,1,1,1],[3,0,1,2,1,2,1,2,1],[3,0,1,1,2,1,2,1,1],[3,0,0,1,1,1,1,1,0]],
   10:[[3,0,1,1,1,1,1,1,1,1],[3,0,1,2,1,2,2,1,2,1],[3,0,1,1,2,2,2,2,1,1],[3,0,0,1,1,1,1,1,1,0]]}
def run(k,cap=15000000):
 tests=[]
 for v in P[k]:
  d=metric(v)
  if any(not 0<=d[a][b]<=3 for a in range(k)for b in range(k)):continue
  h,V,E,rep,A,root,p=quotient(v,d)
  inp=f'{k} {len(rep)} {len(A)} {root} {p}\n'+''.join(f'{s} {t} {l} {w}\n'for s,t,l,w in A)
  for seed in (0,11,97):
   line,ans=subprocess.check_output(['/tmp/agent_uniform_quotient',str(cap),str(seed)],input=inp,text=True).splitlines();print(k,v,h,V,E,'quotient',len(rep),len(A),seed,line,flush=True)
   tests.append([v,h,V,E,len(rep),len(A),seed,line])
   if line.startswith('FOUND'):
    W=[];phase=p
    for i in map(int,ans.split()):
     s,t,l,w=A[i];W.append((rep[s][1]-phase)%k);phase=(phase+w)%k
    assert phase==p
    r=direct(W,k,3);assert 'S'in r
    print('UNIFORM COMPLETE',r['uniform contact'],flush=True)
    json.dump({'k':k,'n':3,'W':W,'d':r['d'],'contacts':r['ct'],'S':r['S']},open(f'agent-difference-reach-{k}-uniform-witness.json','w'))
    json.dump(tests,open(f'agent-uniform-quotient-{k}-pilot.json','w'));return
   if line.startswith('UNSAT'):break
  json.dump(tests,open(f'agent-uniform-quotient-{k}-pilot.json','w'))
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2])if len(sys.argv)>2 else 15000000)
