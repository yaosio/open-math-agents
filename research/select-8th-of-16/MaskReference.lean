import PermutationMask
namespace SelectionProjection.Certificate
def maskRefCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (ref : Reference n) : Bool :=
  match prior[ref.1]? with
  | none => false
  | some c => decide (c.n = n ∧ c.k = k ∧ b ≤ c.b) &&
      maskRenameCheck P c.rows ref.2

theorem maskRefCheck_sound {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (ref : Reference n) (hp : ∀ c, c ∈ prior → c.Sound)
    (h : maskRefCheck prior P k b ref = true) : Hard P k b := by
  apply fastRefCheck_sound prior P k b ref hp
  unfold maskRefCheck at h
  unfold fastRefCheck
  split at h
  · contradiction
  · rename_i c hc
    rw [hc]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1,maskRenameCheck_valid h.2⟩

#print axioms maskRefCheck_sound
end SelectionProjection.Certificate
