"""Local checked lookup chunks with packed claim/rule data. The
semantic checker is unchanged; earlier facts are supplied by named
proofs, and current chunks cannot refer to future indices."""
import re,sys,copy
from pathlib import Path
s0=Path('pack_lean_rules.py').read_text();exec(s0[:s0.index('src=open')])
s1=Path('pack_extra_table.py').read_text();exec(s1[s1.index("arity['.opening']"):s1.index("s=Path(sys.argv[1])")])
src=Path(sys.argv[1]).read_text();width=int(sys.argv[3])
C=[];R=[]
for m in re.finditer(r'def cblock\d+ : List PackedClaim := \[(.*?)\](?=\ndef|\Z)',src,re.S):C.extend(parse('['+m.group(1)+']'))
for m in re.finditer(r'def rblock\d+ : List ExtraRule := \[(.*?)\](?=\ndef|\Z)',src,re.S):R.extend(parse('['+m.group(1)+']'))
assert len(C)==len(R) and C
def references(extra):
 r,projected,ext=extra;tag,*a=r;refs=[]
 if tag in ('.reference','.opening'):refs.append(a[0])
 elif tag=='.classFirst':
  for ch in a[4]:refs.append(ch[-1])
  refs.extend(x for x in ext if x is not None)
 return refs
out=['import ChunkLookupLedger','namespace SelectionProjection.Certificate.CoverageGeneral','open MaskGeneral','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000']
def arrstr(xs):return '#['+','.join(xs)+']'
for i,x in enumerate(C):out.append(f'def c{i} : PackedClaim := decodePackedClaim {hex(claim(x))}')
for start in range(0,len(C),width):
 end=min(start+width,len(C));m=end-start
 prior=set()
 for i in range(start,end):
  for ref0 in references(R[i]):
   j=ref0[0]
   if j<i and j<start:prior.add(j)
   # Extra-choice dummy ref may be equal/future; semantic checker
   # ignores it, but remap deterministically to zero.
 prior=sorted(prior);p=len(prior);mp={j:i for i,j in enumerate(prior)}
 mp.update({j:p+j-start for j in range(start,end)})
 tag=str(start//width)
 out.append(f'def cp{tag} : Array PackedClaim := {arrstr(["c"+str(i)for i in prior])}')
 out.append(f'def cc{tag} : Array PackedClaim := {arrstr(["c"+str(i)for i in range(start,end)])}')
 local=[]
 for i in range(start,end):
  r=copy.deepcopy(R[i])
  for x in references(r):x[0]=mp.get(x[0],0)
  local.append('unpackExtraRule '+vals(encodeExtra(r)))
 out.append(f'def cr{tag} : Array ExtraRule := {arrstr(local)}')
 out.append(f'def lc{tag} : ClaimLookup := chunkC cp{tag} cc{tag}')
 out.append(f'def lr{tag} : ℕ → Option ExtraRule := chunkR {p} cr{tag}')
 out.append(f"theorem check{tag} : (List.range' {p} {m}).all (checkAt lc{tag} lr{tag})=true := by decide +kernel")
 # Proofs are supplied separately from the data seen by the evaluator.
 xs=arrstr([f'⟨c{i},hc{i}⟩'for i in prior])
 out.append(f'theorem chunk{tag} : ∀ i<{p+m},∀ c,lc{tag} i=some c→c.Sound :=\n  checkChunk_sound lc{tag} lr{tag} {p} {m} (chunkPrior_sound {xs} cp{tag} cc{tag} (by rfl)) check{tag}')
 for i in range(start,end):
  out.append(f'theorem hc{i} : c{i}.Sound := chunk{tag} {p+i-start} (by decide) _ (by rfl)')
out.append(f'#print axioms hc{len(C)-1}\nend SelectionProjection.Certificate.CoverageGeneral')
Path(sys.argv[2]).write_text('\n'.join(out)+'\n')
print('claims',len(C),'chunk size',width,'bytes',len(Path(sys.argv[2]).read_bytes()))
