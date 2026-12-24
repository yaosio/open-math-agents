import FastReference
namespace SelectionProjection.Certificate

theorem addEdge_respects {n : ℕ} {P : Matrix n} {x y : Fin n}
    {v : Fin n → ℕ} (hp : ∀ i j, rel P i j → v i < v j)
    (hxy : v x < v y) : ∀ i j, rel (addEdge P x y) i j → v i < v j := by
  intro i j h
  simp only [rel,addEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with h|⟨hi,hj⟩
  · exact hp i j h
  · have hix : v i ≤ v x := by
      rcases hi with rfl|hi
      · exact le_rfl
      · exact Nat.le_of_lt (hp i x hi)
    have hyj : v y ≤ v j := by
      rcases hj with rfl|hj
      · exact le_rfl
      · exact Nat.le_of_lt (hp y j hj)
    omega

/-- One outcome-independent opening step loses at most one unit of the
parent's lower bound. The isomorphism is explicitly checked. -/
theorem symmetricStep_sound {n : ℕ} {P : Matrix n} {x y : Fin n}
    {f : Fin n → Fin n} {k b : ℕ}
    (hne : x ≠ y) (hc : fastRenameCheck (addEdge P x y) (addEdge P y x) f = true)
    (hp : Hard P k (b+1)) : Hard (addEdge P x y) k b := by
  -- If outcome A were easy, its relabeling would be easy on B too.
  rintro ⟨a,ha⟩
  have hc' := hc
  simp only [fastRenameCheck,Bool.and_eq_true,allFin_iff] at hc'
  have hi : Function.Injective f := by
    intro i j hij
    simpa [hij] using hc'.1 i j
  have hs : Function.Surjective f := Finite.surjective_of_injective hi
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hi,hs⟩
  have hmap : ∀ i j, rel (addEdge P x y) i j → rel (addEdge P y x) (f i) (f j) := by
    intro i j hh
    have hm := hc'.2 i j
    simpa [rel,show addEdge P x y i j = true from hh] using hm
  have hb := selectsWithin_rename a e (rel (addEdge P x y)) (rel (addEdge P y x)) k b hmap ha
  apply hp
  refine ⟨.cmp x y a (a.rename e),?_⟩
  intro v hv hP
  by_cases hxy : v x < v y
  · obtain ⟨hr,hb'⟩ := ha v hv (addEdge_respects hP hxy)
    simpa [Tree.run,Tree.trace,hxy,Nat.add_comm] using And.intro hr (Nat.succ_le_succ hb')
  · have hyx : v y < v x := by
      have hh : v x ≠ v y := hv.ne hne
      omega
    obtain ⟨hr,hb'⟩ := hb v hv (addEdge_respects hP hyx)
    simpa [Tree.run,Tree.trace,hxy,Nat.add_comm] using And.intro hr (Nat.succ_le_succ hb')

structure OpeningStep (n : ℕ) where
  x : Fin n
  y : Fin n
  perm : Fin n → Fin n

def applyOpening {n : ℕ} (P : Matrix n) : List (OpeningStep n) → Matrix n
  | [] => P
  | s::ss => applyOpening (addEdge P s.x s.y) ss

def openingCheck {n : ℕ} (P : Matrix n) : List (OpeningStep n) → Bool
  | [] => true
  | s::ss =>
    decide (s.x ≠ s.y) &&
    fastRenameCheck (addEdge P s.x s.y) (addEdge P s.y s.x) s.perm &&
    openingCheck (addEdge P s.x s.y) ss

theorem openingCheck_sound {n : ℕ} (P : Matrix n) (steps : List (OpeningStep n))
    (k b : ℕ) (h : openingCheck P steps = true)
    (hp : Hard P k (b+steps.length)) :
    Hard (applyOpening P steps) k b := by
  induction steps generalizing P with
  | nil => simpa [applyOpening] using hp
  | cons s ss ih =>
    simp only [openingCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hne,hc⟩,hr⟩ := h
    simp only [applyOpening]
    apply ih (addEdge P s.x s.y) hr
    apply symmetricStep_sound hne hc
    simpa [Nat.add_assoc] using hp

#print axioms symmetricStep_sound
#print axioms openingCheck_sound
end SelectionProjection.Certificate
