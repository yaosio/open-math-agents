import Mathlib.Tactic
namespace ModBound
inductive Reachable : ℕ → ℕ → Prop
  | one : Reachable 1 1
  | add {x y a b} : Reachable x a → Reachable y b → Reachable (x+y) (a+b)
  | mul {x y a b} : Reachable x a → Reachable y b → Reachable (x*y) (a+b)

theorem pos {x k : ℕ} (h : Reachable x k) : 0 < x := by
  induction h with
  | one => decide
  | add _ _ ha hb => omega
  | mul _ _ ha hb => exact Nat.mul_pos ha hb

abbrev T := Array (Array ℕ)
def U (t : T) (k r : ℕ) : ℕ := (t[k]?.getD #[])[r]?.getD 0

def checkPair (m : ℕ) (t : T) (a b r s : ℕ) : Bool :=
  if U t a r=0 ∨ U t b s=0 then true else
    decide (U t a r + U t b s ≤ U t (a+b) ((r+s)%m)) &&
    decide (U t a r * U t b s ≤ U t (a+b) ((r*s)%m))

def checkCost (m : ℕ) (t : T) (k : ℕ) : Bool :=
  (List.range (k+1)).all fun a =>
    (List.range m).all fun r => (List.range m).all fun s => checkPair m t a (k-a) r s

def checkTable (m K : ℕ) (t : T) : Bool :=
  decide (0<m) && decide (1≤U t 1 (1%m)) &&
    (List.range (K+1)).all (checkCost m t)

lemma checkPair_sound {m a b r s : ℕ} {t : T}
    (h₁ : 0<U t a r) (h₂ : 0<U t b s) (hc : checkPair m t a b r s = true) :
    U t a r + U t b s ≤ U t (a+b) ((r+s)%m) ∧
      U t a r * U t b s ≤ U t (a+b) ((r*s)%m) := by
  simp only [checkPair, if_neg (show ¬ (U t a r=0 ∨ U t b s=0) by omega), Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc

/-- A checked table bounds every expression with the given value residue. -/
theorem bound {m K : ℕ} {t : T} (hc : checkTable m K t = true) {x k : ℕ}
    (hr : Reachable x k) (hk : k ≤ K) : x ≤ U t k (x%m) := by
  have h := hc
  simp only [checkTable, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hm,hbase⟩,hall⟩ := h
  induction hr with
  | one => exact hbase
  | @add x y a b hx hy ihx ihy =>
    have ux := ihx (by omega); have uy := ihy (by omega)
    have hcost := List.all_eq_true.mp hall (a+b) (List.mem_range.mpr (by omega))
    unfold checkCost at hcost
    have hA := List.all_eq_true.mp hcost a (List.mem_range.mpr (by omega))
    have hR := List.all_eq_true.mp hA (x%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
    have hS := List.all_eq_true.mp hR (y%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
    rw [show a+b-a=b by omega] at hS
    have H := checkPair_sound (lt_of_lt_of_le (pos hx) ux) (lt_of_lt_of_le (pos hy) uy) hS
    rw [Nat.add_mod]
    exact (Nat.add_le_add ux uy).trans H.1
  | @mul x y a b hx hy ihx ihy =>
    have ux := ihx (by omega); have uy := ihy (by omega)
    have hcost := List.all_eq_true.mp hall (a+b) (List.mem_range.mpr (by omega))
    unfold checkCost at hcost
    have hA := List.all_eq_true.mp hcost a (List.mem_range.mpr (by omega))
    have hR := List.all_eq_true.mp hA (x%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
    have hS := List.all_eq_true.mp hR (y%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
    rw [show a+b-a=b by omega] at hS
    have H := checkPair_sound (lt_of_lt_of_le (pos hx) ux) (lt_of_lt_of_le (pos hy) uy) hS
    rw [Nat.mul_mod]
    exact (Nat.mul_le_mul ux uy).trans H.2
#print axioms bound
end ModBound
