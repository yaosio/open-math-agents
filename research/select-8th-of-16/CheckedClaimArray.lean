import PackedMaskRules
namespace SelectionProjection.Certificate.MaskGeneral
structure CheckedClaim where
  claim : PackedClaim
  sound : claim.Sound

def CheckedClaim.claims (xs : Array CheckedClaim) : Array PackedClaim :=
  xs.map CheckedClaim.claim

theorem CheckedClaim.claims_sound (xs : Array CheckedClaim) :
    ∀ c ∈ claims xs, c.Sound := by
  intro c hc
  obtain ⟨a,ha,rfl⟩ := Array.mem_map.mp hc
  exact a.sound

theorem checkedStep (xs : Array CheckedClaim) (c : PackedClaim) (r : Rule)
    (h : step (CheckedClaim.claims xs) c r = true) : c.Sound :=
  step_sound _ c r (CheckedClaim.claims_sound xs) h

def makeChecked (xs : Array CheckedClaim) (c : PackedClaim) (r : Rule)
    (h : step (CheckedClaim.claims xs) c r = true) : CheckedClaim :=
  ⟨c,checkedStep xs c r h⟩

#print axioms checkedStep
end SelectionProjection.Certificate.MaskGeneral
