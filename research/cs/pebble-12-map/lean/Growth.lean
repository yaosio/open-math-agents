import ConnectedCriterion
namespace PebbleDual

/-- Two valid steps grow coordinate sum by at most 8/3 plus an
absolute additive error. This is sharper than the naive factor four. -/
theorem two_step_weight (x y z : State) (h₁ : step x = some y)
    (h₂ : step y=some z) : 3*weight z ≤ 8*weight x+12 := by
  obtain ⟨u,v⟩ := x
  unfold step at h₁
  dsimp at h₁
  split at h₁
  · injection h₁ with he
    subst y
    unfold step at h₂
    dsimp at h₂
    split at h₂
    · injection h₂ with he
      subst z
      unfold weight
      dsimp
      omega
    · split at h₂
      · injection h₂ with he
        subst z
        unfold weight
        dsimp
        omega
      · contradiction
  · split at h₁
    · injection h₁ with he
      subst y
      unfold step at h₂
      dsimp at h₂
      split at h₂
      · injection h₂ with he
        subst z
        unfold weight
        dsimp
        omega
      · split at h₂
        · injection h₂ with he
          subst z
          unfold weight
          dsimp
          omega
        · contradiction
    · contradiction

#print axioms two_step_weight
end PebbleDual
