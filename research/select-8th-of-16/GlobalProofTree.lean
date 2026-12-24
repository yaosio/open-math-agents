import GlobalOtherSteps
import RunStarts
namespace SelectionProjection.Certificate.WideGeneral

/-- A batch certifies a set of real claim IDs, assuming only their
strictly earlier claims. This is independent of how its arithmetic
checks are organized (grouped, analytic, projection, or opening). -/
structure GlobalBatchProof (T:CompactClaimTable) where
  mask:ℕ
  sound:∀ i,mask.testBit i=true→(∀ j,j<i→(T.claim j).Sound)→(T.claim i).Sound

inductive GlobalProofTree (T:CompactClaimTable) where
  | leaf (b:GlobalBatchProof T)
  | join (a b:GlobalProofTree T)

def GlobalProofTree.cover {T:CompactClaimTable}:GlobalProofTree T→ℕ
  | .leaf b=>b.mask
  | .join a b=>strictNat a.cover fun x=>strictNat b.cover fun y=>x|||y

theorem GlobalProofTree.sound {T:CompactClaimTable} (R:GlobalProofTree T)
    {i:ℕ} (h:R.cover.testBit i=true) (he:∀ j,j<i→(T.claim j).Sound):
    (T.claim i).Sound := by
  induction R with
  | leaf b=>exact b.sound i h he
  | join a b ha hb=>
    simp only [GlobalProofTree.cover,strictNat_eq,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ha h
    · exact hb h

/-- Exact whole-graph proof: every index belongs to a checked batch;
strong induction discharges all earlier-reference hypotheses. -/
theorem GlobalProofTree.tableSound {T:CompactClaimTable} (R:GlobalProofTree T)
    (h:R.cover&&&(2^T.count-1)=2^T.count-1):
    ∀ i,i<T.count→(T.claim i).Sound := by
  apply compactClaimTable_sound
  intro i hi he
  have hbit:(2^T.count-1).testBit i=true:=by
    simp [Nat.testBit_two_pow_sub_one,hi]
  have hh:=congrArg (fun w:ℕ=>w.testBit i) h
  simp only [Nat.testBit_and,hbit,Bool.and_true] at hh
  exact R.sound hh he

#print axioms GlobalProofTree.tableSound
end SelectionProjection.Certificate.WideGeneral
