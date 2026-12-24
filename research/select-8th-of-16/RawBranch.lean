import LinearProjection
namespace SelectionProjection.Certificate

def rawEdge {n : ℕ} (P : Matrix n) (x y : Fin n) : Matrix n :=
  fun i j => P i j || (i == x && j == y)

theorem rawEdge_respects_addEdge {n : ℕ} {P : Matrix n}
    {x y : Fin n} {v : Fin n → ℕ}
    (h : ∀ i j, rel (rawEdge P x y) i j → v i < v j) :
    ∀ i j, rel (addEdge P x y) i j → v i < v j := by
  have hxy : v x < v y := h x y (by simp [rawEdge,rel])
  have hP : ∀ i j, P i j = true → v i < v j :=
    fun i j hij => h i j (by simp [rawEdge,rel,hij])
  intro i j hij
  simp only [rel,addEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hij
  rcases hij with hp|⟨hi,hj⟩
  · exact hP i j hp
  · have hix : v i ≤ v x := by
      rcases hi with rfl|hi
      · exact le_rfl
      · exact (hP i x hi).le
    have hyj : v y ≤ v j := by
      rcases hj with rfl|hj
      · exact le_rfl
      · exact (hP y j hj).le
    exact lt_of_le_of_lt hix (lt_of_lt_of_le hxy hyj)

theorem hardAddEdge_of_raw {n : ℕ} {P : Matrix n} {x y : Fin n} {k b : ℕ}
    (h : Hard (rawEdge P x y) k b) : Hard (addEdge P x y) k b := by
  rintro ⟨t,ht⟩
  exact h ⟨t,fun v hv hp => ht v hv (rawEdge_respects_addEdge hp)⟩

/-- Avoid computing a transitive closure for each branch reference,
unless the reference itself uses a cut that needs the closure. -/
def rawBranchRefCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n)
    (x y : Fin n) (k b : ℕ) (R : GeneralRef) : Bool :=
  match R.cut with
  | none => reverseRefCheck prior (rawEdge P x y) k b R
  | some _ => linearGeneralRefCheck prior (addEdge P x y) k b R

theorem rawBranchRefCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {x y : Fin n} {k b : ℕ} {R : GeneralRef}
    (hp : ∀ q ∈ prior, q.Sound)
    (h : rawBranchRefCheck prior P x y k b R = true) : Hard (addEdge P x y) k b := by
  unfold rawBranchRefCheck at h
  split at h
  · exact hardAddEdge_of_raw (reverseRefCheck_sound hp h)
  · exact linearGeneralRefCheck_sound hp h

#print axioms rawBranchRefCheck_sound
end SelectionProjection.Certificate
