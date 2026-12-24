import PackedNoXYWide
import PlaneExtract
namespace SelectionProjection.Certificate.WideGeneral

/-- Groups occupying a 2^s lane block are checked simultaneously across
all bit planes. Only the starting lane of each block is required. -/
def planeBlockOrCheck (W required s:ℕ):Bool :=
  decide (required&&&spreadOr 1 s W=required)

theorem planeBlockOrCheck_sound {W required width l s:ℕ}
    (h:planeBlockOrCheck W required s=true)
    (hl:l+2^s≤width) (p:Fin 256)
    (hr:(planeWord required width l 256).testBit p.val=true):
    ∃ a:ℕ,a<2^s ∧ (planeWord W width (l+a) 256).testBit p.val=true := by
  simp only [planeBlockOrCheck,decide_eq_true_eq] at h
  simp only [planeWord_bit,p.isLt,decide_true,Bool.true_and] at hr
  have hh:=(and_eq_left_iff_bits _ _).mp h _ hr
  obtain ⟨a,ha,hb⟩:=(spreadOr_bit _ _ _ _).mp hh
  refine ⟨a,ha,?_⟩
  simpa [planeWord_bit,p.isLt,Nat.add_assoc] using hb

#print axioms planeBlockOrCheck_sound
end SelectionProjection.Certificate.WideGeneral
