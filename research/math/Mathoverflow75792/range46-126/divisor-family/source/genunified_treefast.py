"""Generate the unified 60–65 certificate, conditional only on the stated m243 envelope."""
from pathlib import Path
import sys,json
sys.set_int_max_str_digits(0)
def tree(n,expr,default):
 def go(l,r):
  if r-l==1:return expr(l)
  mid=(l+r)//2
  return f'if j<{mid} then ({go(l,mid)}) else ({go(mid,r)})'
 return f'fun j => if j<{n} then ({go(0,n)}) else {default}'
p=Path('intcomplexity');D=json.load(open(p/'family-min-m243b30-60-65.json'));rows=json.load(open(p/'rows-light-m243b30-60-65.json'));slots=json.load(open(p/'hash-slots-m243b30.json'))
f,ws,xs=D['factors'],D['weights'],D['residuals'];N=len(xs)
vals=[1]
for pr,e in f: vals=[v*pr**a for a in range(e+1) for v in vals]
ids={vals[i]:i for i,k in D['exact_indices']};byM={r['m']:r for r in rows}
src=sum(x<<(3*i) for i,x in enumerate(xs));F=sum(x<<(5*i) for i,x in enumerate(xs));R=sum(x<<(5*i) for i,x in enumerate(xs[::-1]))
s=(p/'lean/UnifiedValidityFast.lean').read_text()
orig=(p/'lean/NoThreshold60to65.lean').read_text()
s+=orig[orig.index('namespace FastPrime\n'):orig.index('namespace PowerTwoRange60to65\n')]
s+='namespace UnifiedConcrete\nopen Mathoverflow75792 UnifiedRows UnifiedCertificate FamilyMask FamilyFactor FamilyCompact FamilyShape FamilyWord AuthoritativeLookup\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
s+=orig[orig.index('def pData :'):orig.index('structure Cert where',orig.index('def pData :'))]
tables=json.load(open(p/'periodic-243-30.json'));s+='\n'
for j,row in enumerate(tables['small']+tables['C']):s+=f'def tr{j} : Array ℕ := #['+','.join(map(str,row))+']\n'
s+='def tabAt : ℕ → Array ℕ := '+tree(33,lambda j:f'tr{j}','#[]')+'\n'
s+='''def U (m k : ℕ) : ℕ := let idx := if k<30 then k else 30+(k-30)%3
  3^((k-30)/3)*((tabAt idx)[m%243]?).getD 0
def cheap (m k : ℕ) : Bool := cheapG m k || decide (U m k<m)
def ModBound : Prop := ∀ m k, Reachable m k → m≤U m k
lemma cheap_sound (hmod : ModBound) : CheapSound cheap := by
  intro m k hk hc hr
  simp only [cheap,Bool.or_eq_true,decide_eq_true_eq] at hc
  rcases hc with h|h
  · exact cheapG_sound hk h hr
  · exact (not_lt_of_ge (hmod m k hr)) h
'''
s+='def dims : List Dim := ['+','.join(f'⟨{pr},{e+1},{e},{w}⟩' for (pr,e),w in zip(f[::-1],ws[::-1]))+']\n'
s+=f'def source : ℕ := {src}\ndef forward : ℕ := {F}\ndef backward : ℕ := {R}\n'
s+='structure Meta where\n  fs : List (ℕ×ℕ)\n  c : ℕ\n  addCode : ℕ\n  code : ℕ\n  fi : Option ℕ\ndef emptyMeta : Meta := ⟨[],0,0,0,none⟩\n'
# ordinary key lookup table chunked, entire metadata available via same slots
for j in range(0,len(slots),32):
 v=[]
 for r in slots[j:j+32]:
  if r is None:v.append('emptyMeta');continue
  r=byM[r['m']];i=ids.get(r['m'])
  fs='[]' if i is not None else '['+','.join(f'({pr},{e})' for pr,e in r['fs'])+']'
  v.append(f'⟨{fs},{r["c"]},{r["addCode"]},{0 if i is not None else r["code"]},'+('none' if i is None else f'some {i}')+'⟩')
 s+=f'def chunk{j//32} : Array Meta := #['+',\n'.join(v)+']\n'
s+='def chunkAt : ℕ → Array Meta := '+tree((len(slots)+31)//32,lambda j:f'chunk{j}','#[]')+'\n'
for j in range(0,len(slots),32):
 code=sum(((r['m']<<8)+r['k'] if r else 0)<<(74*i) for i,r in enumerate(slots[j:j+32]))
 s+=f'def keys{j//32} : ℕ := {code}\n'
s+='def keyChunk : ℕ → ℕ := '+tree((len(slots)+31)//32,lambda j:f'keys{j}','0')+'\n'
s+='''def keyAt (j : ℕ) : AuthoritativeLookup.Claim :=
  let z:=(keyChunk (j/32) >>> (74*(j%32)))%2^74
  ⟨z>>>8,z%256⟩
def rowAt (j : ℕ) : Row :=
  let md:=((chunkAt (j/32))[j%32]?).getD emptyMeta
  let key:=keyAt j
  ⟨key.m,key.k,md.fs,md.c,md.addCode,md.code,md.fi⟩
def hash (m c : ℕ) : ℕ := (m%2411+c*((m/2411)%2411)+c*c*((m/2411^2)%2411))%2411
def hashes (m : ℕ) : List ℕ := [hash m 1,hash m 43,hash m 87]
def certificate : Cert :=
  ⟨dims,source,2,3,2411,keyAt,hashes⟩
lemma dimValid : Valid dims := by
  intro d h
  simp only [dims,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h <;> subst d <;> constructor <;> norm_num
lemma fwd : forward=convertWord 2 4 false 15 27648 source := by decide +kernel
lemma revd : backward=convertWord 2 4 true 15 27648 source := by decide +kernel
def checkSparseBlock (j : ℕ) : Bool := (List.range 16).all fun i => if 16*j+i<2411 then sparseValid certificate cheap ps forward backward rowAt (16*j+i) else true
def checkFamilyBlock (j : ℕ) : Bool := (List.range 128).all fun i => familyValidFast certificate cheap (128*j+i)
'''
# small sample first; complete if command full
kind=sys.argv[1] if len(sys.argv)>1 else 'sample'
if kind=='sample':
 s+='lemma sparseSample : checkSparseBlock 0=true := by decide +kernel\n#check sparseSample\nlemma familySample : checkFamilyBlock 0=true := by decide +kernel\n#check familySample\n'
else:
 for j in range((len(slots)+15)//16):
  s+=f'lemma sp{j} : checkSparseBlock {j}=true := by decide +kernel\n'
  if j%8==0:s+=f'#check sp{j}\n'
 for j in range(N//128):
  s+=f'lemma fp{j} : checkFamilyBlock {j}=true := by decide +kernel\n'
  if j%8==0:s+=f'#check fp{j}\n'
 s+='lemma sparseBlocks : ∀ j<151, checkSparseBlock j=true := by\n  intro j hj; interval_cases j\n'+''.join(f'  · exact sp{j}\n' for j in range(151))
 s+='lemma familyBlocks : ∀ j<216, checkFamilyBlock j=true := by\n  intro j hj; interval_cases j\n'+''.join(f'  · exact fp{j}\n' for j in range(216))
 s+='''lemma sparseAll : ∀ j<certificate.nSparse,sparseValid certificate cheap ps forward backward rowAt j=true := by
  intro j hj
  change j<2411 at hj
  have hh := sparseBlocks (j/16) (by omega)
  unfold checkSparseBlock at hh
  have h := List.all_eq_true.mp hh (j%16) (List.mem_range.mpr (by omega))
  rw [show 16*(j/16)+j%16=j by omega,if_pos hj] at h
  exact h
lemma familyAll : ∀ i<certificate.N,familyValid certificate cheap i=true := by
  intro i hi
  change i<27648 at hi
  have hh := familyBlocks (i/128) (by omega)
  unfold checkFamilyBlock at hh
  have h := List.all_eq_true.mp hh (i%128) (List.mem_range.mpr (by omega))
  rw [show 128*(i/128)+i%128=i by omega,familyValidFast_eq _ _ _ dimValid] at h
  exact h
theorem allClaims (hmod : ModBound) : ∀ j<certificate.total, ¬ Reachable (certificate.atSlot j).m (certificate.atSlot j).k :=
  all_valid (cheap_sound hmod) primes_sound dimValid (by decide) (by decide) (by decide +kernel) fwd revd sparseAll familyAll
'''
 for n in range(60,66):
  j=next(i for i,r in enumerate(slots) if r and r['m']==2**n)
  s+=f'theorem n{n} (hmod : ModBound) : ¬ Reachable (2^{n}) (2*{n}-1) := by\n  have hh := allClaims hmod ({N+j}) (by decide)\n  have he : (certificate.atSlot {N+j}).m=2^{n} := by decide +kernel\n  have hk : (certificate.atSlot {N+j}).k=2*{n}-1 := by decide +kernel\n  rwa [he,hk] at hh\n'
 s+='#print axioms n65\n'
s+='end UnifiedConcrete\n'
(p/f'lean/UnifiedConcreteTreeFast{kind.title()}.lean').write_text(s);print('bytes',len(s.encode()),'mode',kind)
