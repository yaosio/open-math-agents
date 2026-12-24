import re,ast,sys
from projection_bound import below
from benes_route import route,verify
src=open('ProjectionBenchcachedBlock.lean').read();sample=[]
def rect(s,t):return sum(t<<(16*i)for i in range(16)if s>>i&1)
def pack(words):return sum(w<<(256*i)for i,w in enumerate(words))
for i in range(24):
 q=re.search(rf'^def a{i} : PackedClaim := ⟨(\d+),(\d+),(\d+),#(\[[^\]]*\])⟩$',src,re.M)
 p=re.search(rf'^def c{i} : PackedClaim := ⟨(\d+),(\d+),(\d+),#(\[[^\]]*\])⟩$',src,re.M)
 r=re.search(rf'^def R{i} : GeneralRef := (.*)$',src,re.M)
 m,j,w,Q=q.groups();n,k,b,P=p.groups();R=r[1];n,m=int(n),int(m)
 P=ast.literal_eval(P);Q=tuple(ast.literal_eval(Q))
 perm,keep,em,z=[ast.literal_eval(a)for a in re.findall(r'#(\[[^\]]*\])',R)]
 if ',true,some' in R:Q=below(Q)
 f=[None]*16
 for u,v in zip(em,perm):f[u]=v
 unused=[j for j in range(16)if j not in perm]
 for j in range(16):
  if f[j]is None:f[j]=unused.pop(0)
 st=route(f);verify(f,st)
 S=sum(1<<j for j in em);pd=sum(x<<(16*j)for j,x in enumerate(P));qd=sum(x<<(16*j)for j,x in enumerate(Q))
 sample.append((n,m,pd,qd,S,em,st))
for mode in ('single','wide'):
 out=['import WideBenes','namespace SelectionProjection.Certificate','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000']
 if mode=='wide':
  A=pack([p&rect(S,S)for n,m,p,q,S,em,st in sample]);Q=pack([q for n,m,p,q,S,em,st in sample])
  stages=[]
  for z in range(7):
   d=sample[0][-1][z][0]
   assert all(x[-1][z][0]==d for x in sample)
   rows=pack([rect(x[-1][z][1],65535)for x in sample])
   cols=pack([rect(65535,x[-1][z][1])for x in sample])
   stages.append(f'⟨{d},0x{rows:x},0x{cols:x}⟩')
  out.extend([f'def WA : ℕ := 0x{A:x}',f'def WQ : ℕ := 0x{Q:x}',
    'def xs : List WideStage := ['+',\n'.join(stages)+']',
    'theorem hg : xs.all wideStageCheck=true := by decide +kernel',
    'theorem hwhole : WA &&& wideRoute WQ xs=WA := by decide +kernel'])
 for i,(n,m,p,q,S,em,st)in enumerate(sample):
  st='['+', '.join(f'({a},{b})'for a,b in st)+']'
  out.append(f'def r{i} : Route := {st}')
  stmt=f'benesRefCheck {n} {m} {p} {q} {S} #{em} r{i}=true'
  if mode=='single':out.append(f'theorem t{i} : {stmt} := by decide +kernel')
  else:out.append(f'theorem t{i} : {stmt} := wideBenesRefCheck (l:={i}) hg hwhole (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)')
 out.append('#print axioms t23\nend SelectionProjection.Certificate')
 open(f'WideBenesBench{mode}.lean','w').write('\n'.join(out)+'\n')
