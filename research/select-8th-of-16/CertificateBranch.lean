import RefutationStep

namespace SelectionProjection
namespace Certificate

abbrev Matrix (n : ℕ) := Fin n → Fin n → Bool

def rel {n : ℕ} (P : Matrix n) (i j : Fin n) : Prop := P i j = true

def Hard {n : ℕ} (P : Matrix n) (k b : ℕ) : Prop :=
  ¬ ∃ t : Tree n, selectsWithin t (rel P) k b

def addEdge {n : ℕ} (P : Matrix n) (x y : Fin n) : Matrix n :=
  fun i j => P i j || ((i == x || P i x) && (j == y || P y j))

theorem branch_le_addEdge {n : ℕ} (P : Matrix n) (x y : Fin n) :
    ∀ i j, leftBranch (rel P) x y i j → rel (addEdge P x y) i j := by
  intro i j h
  rcases h with h | ⟨hi,hj⟩
  · simp [rel, addEdge, rel] at *
    exact Or.inl h
  · subst i
    subst j
    simp [rel, addEdge]

/-- All incomparable pairs must have at least one certified hard child. -/
def branchCheck {n : ℕ} (P : Matrix n) (child : Matrix n → Bool) : Bool :=
  decide (∀ i j : Fin n, i ≠ j → P i j = false → P j i = false →
     child (addEdge P i j) = true ∨ child (addEdge P j i) = true)

theorem branchCheck_sound {n : ℕ} {P : Matrix n} {child : Matrix n → Bool}
    {k b : ℕ} (hc : ∀ Q, child Q = true → Hard Q k b)
    (hl : ∀ x : Fin n, ¬ selectsWithin (.leaf x) (rel P) k (b+1))
    (h : branchCheck P child = true) : Hard P k (b+1) := by
  apply refutation_step (rel P) k b hl
  intro x y hne hxy hyx
  have hx : P x y = false := by
    cases he : P x y <;> simp_all [rel]
  have hy : P y x = false := by
    cases he : P y x <;> simp_all [rel]
  have hh := of_decide_eq_true h
  rcases hh x y hne hx hy with ha | hb
  · exact Or.inl (noSelection_weaken (branch_le_addEdge P x y) (hc _ ha))
  · exact Or.inr (noSelection_weaken (branch_le_addEdge P y x) (hc _ hb))

def leafCheck {n : ℕ} (P : Matrix n) (k : ℕ)
    (w : Fin n → Fin n → Fin n) : Bool :=
  decide (∀ e : Fin n, Function.Injective (w e) ∧
    (∀ i j, P i j = true → w e i < w e j) ∧
    (Finset.univ.filter fun a => w e a < w e e).card ≠ k)

theorem leafCheck_sound {n : ℕ} {P : Matrix n} {k b : ℕ}
    {w : Fin n → Fin n → Fin n} (h : leafCheck P k w = true) :
    ∀ e : Fin n, ¬ selectsWithin (.leaf e) (rel P) k b := by
  intro e hs
  have hw := (of_decide_eq_true h) e
  let v : Fin n → ℕ := fun a => (w e a).val
  have hi : Function.Injective v := fun i j hij => hw.1 (Fin.ext hij)
  have hr : ∀ i j, rel P i j → v i < v j := fun i j hij => hw.2.1 i j hij
  have hh := (hs v hi hr).1
  exact hw.2.2 hh

#print axioms branchCheck_sound
#print axioms leafCheck_sound
end Certificate
end SelectionProjection
