import Mathlib.Data.List.Basic

namespace IntervalCover
abbrev Lit := Nat × Bool
abbrev Clause := List Lit
inductive Cert where
  | leaf (c : Clause)
  | branch (v : Nat) (lo hi : Cert)
  deriving Repr

def verify (C : List Clause) (P : List Lit) : Cert → Bool
  | .leaf c => C.contains c && c.all (fun l => P.contains (l.1, !l.2))
  | .branch v lo hi => verify C ((v,false)::P) lo && verify C ((v,true)::P) hi

def follows (a : Nat → Bool) (P : List Lit) : Prop :=
  ∀ l ∈ P, a l.1 = l.2

/-- A checked branching certificate gives an explicitly falsified clause for every assignment.
    In the interval application a falsified blocking clause means the placement belongs to that interval. -/
theorem sound (C : List Clause) (P : List Lit) (t : Cert)
    (h : verify C P t = true) (a : Nat → Bool) (ha : follows a P) :
    ∃ c ∈ C, ∀ l ∈ c, a l.1 ≠ l.2 := by
  induction t generalizing P with
  | leaf c =>
      simp only [verify, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at h
      refine ⟨c,h.1,?_⟩
      intro l hl
      have hh := ha (l.1, !l.2) (h.2 l hl)
      change a l.1 = !l.2 at hh
      rw [hh]
      cases l.2 <;> decide
  | branch v lo hi ilo ihi =>
      simp only [verify, Bool.and_eq_true] at h
      cases hv : a v with
      | false =>
          apply ilo _ h.1
          intro l hl
          rcases List.mem_cons.mp hl with he|he
          · rw [he]; exact hv
          · exact ha l he
      | true =>
          apply ihi _ h.2
          intro l hl
          rcases List.mem_cons.mp hl with he|he
          · rw [he]; exact hv
          · exact ha l he

theorem covers (C : List Clause) (t : Cert) (h : verify C [] t = true) :
    ∀ a : Nat → Bool, ∃ c ∈ C, ∀ l ∈ c, a l.1 ≠ l.2 := by
  intro a
  exact sound C [] t h a (by simp [follows])

#print axioms covers
end IntervalCover
