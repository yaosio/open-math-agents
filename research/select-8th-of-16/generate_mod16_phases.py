"""A true four-hypothesis mathematical reduction of the negative target.
Local research theorem only: LTS's pending positive statement does NOT
currently accept disproof reductions. Each hypothesis has the identical
fixed table and a disjoint mask; it asserts earlier-claim soundness,
never a sibling hypothesis. The glue is one kernel-checked induction."""
import json,pathlib,hashlib
M=json.load(open('Mod16-manifest.json'));N=M['claims'];rid=M['root'];mods=M['modules']
# Equalize predicted verification work: wide blocks dominate. Other
# blocks are much smaller. This is a scheduling heuristic, not a bound.
cost={'Wide':120,'Charged':55,'Project':25,'Other':45}
ph=[[]for _ in range(4)];load=[0]*4
for m in sorted(mods,key=lambda m:-cost[m['kind']]):
 i=min(range(4),key=lambda i:load[i]);ph[i].append(m);load[i]+=cost[m['kind']]
def tree(xs):
 if len(xs)==1:return xs[0]
 n=len(xs)//2;return '(.join '+tree(xs[:n])+' '+tree(xs[n:])+')'
pref='SelectionProjection.Certificate.WideGeneral.'
masks=[0]*4
for i,xs in enumerate(ph):
 for x in xs:
  mk=int(x['mask'],16);assert not(masks[i]&mk);masks[i]|=mk
assert sum(masks)==2**N-1
P='import GlobalExactClaims\nimport WordRoot\nimport GlobalProofTree\nnamespace '+pref+'Mod16Reduction\nopen GlobalExactClaims\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 200000000\n'
for i,m in enumerate(masks,1):
 P+=f'''
def H{i} : Prop := ∀ j : ℕ, ({hex(m)}:ℕ).testBit j=true →
    (∀ k,k<j→(T.claim k).Sound)→(T.claim j).Sound
'''
P+=f'''
def combined (h1:H1) (h2:H2) (h3:H3) (h4:H4) : GlobalProofTree T :=
  .join (.join (.leaf ⟨{hex(masks[0])},h1⟩) (.leaf ⟨{hex(masks[1])},h2⟩))
    (.join (.leaf ⟨{hex(masks[2])},h3⟩) (.leaf ⟨{hex(masks[3])},h4⟩))

theorem phaseCover (h1:H1) (h2:H2) (h3:H3) (h4:H4) :
    (combined h1 h2 h3 h4).cover&&&(2^T.count-1)=2^T.count-1 := by
  unfold combined
  simp only [GlobalProofTree.cover,strictNat_eq]
  decide +kernel

theorem rootIdentity : T.claim {rid}=⟨16,7,28,0⟩ := by
  have h:=linked {rid} (by decide)
  have hr:T.raw {rid}=BT.fastRecord {rid}%2^144:=by rw [h,T.record_raw]
  have hraw:BT.fastRecord {rid}%2^144={hex((16<<120)|(7<<125)|(28<<130))}:=by decide +kernel
  unfold CompactClaimTable.claim
  rw [hr,hraw]
  rfl

theorem main : H1 → H2 → H3 → H4 → ¬ ∃ t:LTSSelect16Statement.Tree,t.Selects8∧t.depth≤28 := by
  intro h1 h2 h3 h4
  have hSound:(T.claim {rid}).Sound :=
    (combined h1 h2 h3 h4).tableSound (phaseCover h1 h2 h3 h4) {rid} (by decide)
  rw [rootIdentity] at hSound
  exact wordRoot_no28 hSound

#print axioms main
end {pref}Mod16Reduction
'''
pathlib.Path('Mod16Reduction.lean').write_text(P)
for i,xs in enumerate(ph,1):
 name=f'Mod16Phase{i}'
 ps=''.join('import '+m['module']+'\n'for m in xs)+'import Mod16Reduction\n'
 leaves=[f"(.leaf {pref}{m['module']}.chunkProof)"for m in xs]
 ps+=f'''
namespace {pref}{name}
open GlobalExactClaims
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000

def phaseTree : GlobalProofTree T := {tree(leaves)}
theorem maskEq : phaseTree.cover={hex(masks[i-1])} := by decide +kernel

theorem result : Mod16Reduction.H{i} := by
  intro j hj he
  exact phaseTree.sound (by rw [maskEq];exact hj) he
#print axioms result
end {pref}{name}
'''
 pathlib.Path(name+'.lean').write_text(ps)
root=''.join(f'import Mod16Phase{i}\n'for i in range(1,5))+f'''
namespace {pref}Mod16PhaseRoot
theorem no28 : ¬ ∃ t:LTSSelect16Statement.Tree,t.Selects8∧t.depth≤28 :=
  Mod16Reduction.main Mod16Phase1.result Mod16Phase2.result Mod16Phase3.result Mod16Phase4.result
#print axioms no28
end {pref}Mod16PhaseRoot
'''
pathlib.Path('Mod16PhaseRoot.lean').write_text(root)
summary=[{'phase':i+1,'modules':[m['module']for m in xs],'claims':sum(m['claims']for m in xs),'estimated_seconds':load[i]}for i,xs in enumerate(ph)]
pathlib.Path('Mod16-phase-plan.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
