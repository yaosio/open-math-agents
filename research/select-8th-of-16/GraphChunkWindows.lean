import GraphChunkLocal
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

def graphWindowCheck (claims : Array WordClaim) (BL : CacheLookup)
    (external : ℕ) (rules : Array LocalGraphRule) (lo count : ℕ) : Bool :=
  allNat count (fun i=>match rules[lo+i]? with
    | none=>false
    | some r=>graphLocalRuleCheck claims BL (external+lo+i) 0 r)

theorem graphChunkLocalCheck_of_windows {claims : Array WordClaim} {BL : CacheLookup}
    {external : ℕ} {rules : Array LocalGraphRule} {width : ℕ}
    (hw:0<width) (hlen:external+rules.size=claims.size)
    (H : ∀ b, b*width<rules.size →
      graphWindowCheck claims BL external rules (b*width) (min width (rules.size-b*width))=true) :
    graphChunkLocalCheck claims BL external rules=true := by
  simp only [graphChunkLocalCheck,Bool.and_eq_true,decide_eq_true_eq,allNat_iff]
  refine ⟨hlen,?_⟩
  intro i
  let b:=i.val/width
  let r:=i.val%width
  have hr:r<width:=Nat.mod_lt _ hw
  have he:b*width+r=i.val:=by
    dsimp [b,r]
    rw [Nat.mul_comm,Nat.add_comm]
    exact Nat.mod_add_div _ _
  have hb:b*width<rules.size:=by omega
  have hri:r<min width (rules.size-b*width):=by omega
  have hh:=H b hb
  simp only [graphWindowCheck,allNat_iff] at hh
  have h0:=hh ⟨r,hri⟩
  have he2:external+b*width+r=external+i.val:=by omega
  change (match rules[b*width+r]? with
    | none=>false
    | some u=>graphLocalRuleCheck claims BL (external+b*width+r) 0 u)=true at h0
  rw [he,he2] at h0
  exact h0

#print axioms graphChunkLocalCheck_of_windows
end SelectionProjection.Certificate.WideGeneral
