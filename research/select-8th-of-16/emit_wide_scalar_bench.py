"""Pack actual group scalar constraints into byte lanes.
Only these constraints are certified by the benchmark, not the full graph.
"""
import sys,json,gzip,collections
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
k=int(sys.argv[1]);N=1<<k;rows=[];prev={}
for mode,obj in stream_items('root-exact-cover.json.gz'):
 if mode!='node':continue
 sid,i,r=obj;n=len(r['P']);rank=r['k']-1;b=r['b']
 if r['rule'][0]=='grouped':
  for D,U,c,rev,perm,ref,ps in r['rule'][1]:
   d=D.bit_count();u=U.bit_count();m=n-d-u;j=rank-d
   if ref[0]=='node':qv=prev[tuple(ref[1:])]
   else:qv=ref[-1]-1
   need=b-c-1;slack=qv-need
   assert d+u+m==n and 0<=j<m and need>=0 and slack>=0
   rows.append((d,u,d+u,m,n,j,rank,c+1,need,b,slack,qv))
   if len(rows)==N:break
 prev[sid,i]=b
 if len(rows)==N:break
assert len(rows)==N
names=('dc','uc','du','m','n','j','pRank','c1','need','pBudget','slack','qBudget')
def packed(vals):
 if len(vals)<=256:return '0x'+(int.from_bytes(bytes(vals),'little').to_bytes(len(vals),'big').hex().lstrip('0') or '0')
 a=len(vals)//2
 return f'(joinWords {packed(vals[:a])} {packed(vals[a:])} {8*a})'
o=['import WideScalarCheck','namespace SelectionProjection.Certificate.ScalarBench','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000','def joinWords (a b d : ℕ) : ℕ := a ||| (b<<<d)']
for name,vals in zip(names,zip(*rows)):o.append(f'def {name} : ℕ := {packed(vals)}')
for i,(a,b,c)in enumerate([('dc','uc','du'),('du','m','n'),('dc','j','pRank'),('c1','need','pBudget'),('need','slack','qBudget')]):
 o.append(f'theorem h{i} : wideAdd8Check {k} {a} {b} {c}=true := by decide +kernel')
o.append('#print axioms h4\nend SelectionProjection.Certificate.ScalarBench')
open(f'WideScalarBench{k}.lean','w').write('\n'.join(o)+'\n')
print('lanes',N,'source bytes',sum(len(l)+1 for l in o),flush=True)
