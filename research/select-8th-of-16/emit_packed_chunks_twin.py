import json,sys
from projection_bound import below
d=json.load(open(sys.argv[1]));n,k=d['n'],d['k'];chunk=int(sys.argv[2])if len(sys.argv)>2 else 16
def arr(xs):return '#['+', '.join(map(str,xs))+']'
def rules(p,b,r):
 tag=r[0]
 if tag=='key':return f'.key {r[1]} {r[2]}'
 if tag=='phi':return f'.phi {arr(below(tuple(p)))} {r[1]} {r[2]}'
 if tag=='zero':return '.zero'
 pred=below(tuple(p));cls=[(p[i],pred[i])for i in range(n)]
 reps=[];choices=[];mapping={};picks=[0]*(n*n)
 for key,(side,j,f) in r[1].items():
  a,c=map(int,key.split(','));x,y=cls[a],cls[c]
  for u,v,sd in ((a,c,side),(c,a,not side)):
   typ=(cls[u],cls[v])
   if typ not in mapping:
    mapping[typ]=len(reps);reps.append(f'({u},{v})');choices.append(f'⟨{str(sd).lower()},{j},{arr(f)}⟩')
   picks[u*n+v]=mapping[typ]
 return f'.twinBranch {arr(reps)} {arr(picks)} {arr(choices)}'

nodes=d['nodes'];o=['import PackedChunksTwin','namespace SelectionProjection.Certificate.Twin','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000','def prefix0 : Array PackedClaim := #[]','theorem sound0 : ∀ q ∈ prefix0, q.Sound := by simp [prefix0]']
for j,start in enumerate(range(0,len(nodes),chunk)):
 ns=nodes[start:start+chunk]
 o.append(f'def rules{j} : Array PackedRuleTwin := '+arr([rules(p,b,r)for p,b,r in ns]))
 o.append(f'def rows{j} : List (PackedClaim × ℕ) := ['+',\n'.join(f'(⟨{n},{k-1},{b},{arr(p)}⟩,{i})'for i,(p,b,r)in enumerate(ns))+']')
 o.append(f'def prefix{j+1} : Array PackedClaim := appendRows prefix{j} rows{j}')
 o.append(f'theorem sound{j+1} : ∀ q ∈ prefix{j+1}, q.Sound := by\n  apply checkedChunk rules{j} prefix{j} rows{j} sound{j}\n  decide')
p,b,_=nodes[d['root']];o.append(f'def finalClaim : PackedClaim := ⟨{n},{k-1},{b},{arr(p)}⟩')
o.append(f'theorem hardRoot : finalClaim.Sound := by\n  apply sound{j+1}\n  exact Array.mem_iff_getElem?.mpr ⟨{d["root"]},by rfl⟩')
o.append('#print axioms hardRoot\nend SelectionProjection.Certificate.Twin')
open(f'ChunkFormalTwin{n}_{k}.lean','w').write('\n\n'.join(o)+'\n')
