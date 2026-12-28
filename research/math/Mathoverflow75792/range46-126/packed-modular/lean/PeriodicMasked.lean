import Mathlib.Tactic
namespace PeriodicMasked
inductive Reachable : ℕ → ℕ → Prop
  | one : Reachable 1 1
  | add {x y a b} : Reachable x a → Reachable y b → Reachable (x+y) (a+b)
  | mul {x y a b} : Reachable x a → Reachable y b → Reachable (x*y) (a+b)

theorem pos {x k : ℕ} (h : Reachable x k) : 0 < x := by
  induction h with
  | one => decide
  | add _ _ ha hb => omega
  | mul _ _ ha hb => exact Nat.mul_pos ha hb

theorem costpos {x k : ℕ} (h : Reachable x k) : 0 < k := by
  induction h with
  | one => decide
  | add _ _ ha hb => omega
  | mul _ _ ha hb => omega

abbrev T := Array (Array ℕ)
def idx (B k : ℕ) := if k < B then k else B + (k-B)%3

def U (B : ℕ) (t : T) (k r : ℕ) : ℕ :=
  3^((k-B)/3) * (t[idx B k]?.getD #[])[r]?.getD 0

lemma scale {B k : ℕ} (t : T) (r : ℕ) (h : B ≤ k) : U B t (k+3) r = 3 * U B t k r := by
  have hd : (k+3-B)/3 = (k-B)/3+1 := by omega
  have hi : idx B (k+3) = idx B k := by unfold idx; split <;> split <;> omega
  unfold U
  rw [hd, hi, pow_succ]
  ac_rfl

def checkPair (m B : ℕ) (t : T) (a b r s : ℕ) : Bool :=
  if U B t a r=0 ∨ U B t b s=0 then true else
  decide (U B t a r + U B t b s ≤ U B t (a+b) ((r+s)%m)) &&
  decide (U B t a r * U B t b s ≤ U B t (a+b) ((r*s)%m))

def checkCost (m B : ℕ) (t : T) (a b : ℕ) : Bool :=
  (List.range m).all fun r => (List.range m).all fun s => checkPair m B t a b r s

def dominated (B : ℕ) (t : T) (a b r : ℕ) : Prop :=
  B+3 ≤ a+b ∧ 3≤a ∧ U B t a r ≤ 3*U B t (a-3) r

def Small (m B : ℕ) (t : T) : Prop :=
  ∀ a b r s, a ≤ b → b ≤ B+2 → r<m → s<m → 0<U B t a r → 0<U B t b s →
      ¬ dominated B t a b r → ¬ dominated B t b a s →
      U B t a r + U B t b s ≤ U B t (a+b) ((r+s)%m) ∧
      U B t a r * U B t b s ≤ U B t (a+b) ((r*s)%m)

lemma checkCost_sound {m B a b : ℕ} {t : T} (hc : checkCost m B t a b = true) {r s : ℕ}
    (hr : r<m) (hs : s<m) (h₁ : 0<U B t a r) (h₂ : 0<U B t b s) :
    U B t a r + U B t b s ≤ U B t (a+b) ((r+s)%m) ∧
      U B t a r * U B t b s ≤ U B t (a+b) ((r*s)%m) := by
  unfold checkCost at hc
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc r (List.mem_range.mpr hr)) s (List.mem_range.mpr hs)
  simp only [checkPair, if_neg (show ¬ (U B t a r=0 ∨ U B t b s=0) by omega), Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- Once the finite closure conditions are checked, the bound is valid at every cost. -/
theorem pair_closed {m B : ℕ} {t : T} (hc : Small m B t) (a b r s : ℕ)
    (hr : r<m) (hs : s<m) (ha : 0<U B t a r) (hb : 0<U B t b s) :
    U B t a r + U B t b s ≤ U B t (a+b) ((r+s)%m) ∧
    U B t a r * U B t b s ≤ U B t (a+b) ((r*s)%m) := by
  generalize he : a+b = n
  induction n using Nat.strong_induction_on generalizing a b r s with
  | h n ih =>
    rw [← he]
    by_cases A : dominated B t a b r
    · obtain ⟨hcost,h3,hdom⟩ := A
      have ra : a = (a-3)+3 := by omega
      have rn : a+b = ((a-3)+b)+3 := by omega
      have Ra := hdom
      have Rn₁ := scale t ((r+s)%m) (show B ≤ (a-3)+b by omega)
      have Rn₂ := scale t ((r*s)%m) (show B ≤ (a-3)+b by omega)
      rw [←rn] at Rn₁ Rn₂
      have hsub : 0<U B t (a-3) r := by omega
      obtain ⟨h₁,h₂⟩ := ih ((a-3)+b) (by omega) (a-3) b r s hr hs hsub hb rfl
      constructor
      · rw [Rn₁]; omega
      · rw [Rn₂]; exact (Nat.mul_le_mul_right _ Ra).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 h₂)
    by_cases J : dominated B t b a s
    · obtain ⟨hcost,h3,hdom⟩ := J
      have rb : b = (b-3)+3 := by omega
      have rn : a+b = (a+(b-3))+3 := by omega
      have Rb := hdom
      have Rn₁ := scale t ((r+s)%m) (show B ≤ a+(b-3) by omega)
      have Rn₂ := scale t ((r*s)%m) (show B ≤ a+(b-3) by omega)
      rw [←rn] at Rn₁ Rn₂
      have hsub : 0<U B t (b-3) s := by omega
      obtain ⟨h₁,h₂⟩ := ih (a+(b-3)) (by omega) a (b-3) r s hr hs ha hsub rfl
      constructor
      · rw [Rn₁]; omega
      · rw [Rn₂]; exact (Nat.mul_le_mul_left _ Rb).trans (by rw [←Nat.mul_assoc,Nat.mul_comm (U B t a r) 3,Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 h₂)
    have Ab : a ≤ B+2 := by
      by_contra! h
      have hsc := scale t r (show B ≤ a-3 by omega)
      rw [←show a = (a-3)+3 by omega] at hsc
      exact A ⟨by omega,by omega,le_of_eq hsc⟩
    have Bb : b ≤ B+2 := by
      by_contra! h
      have hsc := scale t s (show B ≤ b-3 by omega)
      rw [←show b = (b-3)+3 by omega] at hsc
      exact J ⟨by omega,by omega,le_of_eq hsc⟩
    rcases le_total a b with h|h
    · exact hc a b r s h Bb hr hs ha hb A J
    · simpa [Nat.add_comm, Nat.mul_comm] using hc b a s r h Ab hs hr hb ha J A

theorem bound {m B : ℕ} {t : T} (hc : Small m B t) (hm : 0<m) (hbase : 1≤U B t 1 (1%m)) {x k : ℕ}
    (hr : Reachable x k) : x ≤ U B t k (x%m) := by
  induction hr with
  | one => exact hbase
  | @add x y a b hx hy ihx ihy =>
    have H := pair_closed hc a b (x%m) (y%m) (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
      (lt_of_lt_of_le (pos hx) ihx) (lt_of_lt_of_le (pos hy) ihy)
    rw [Nat.add_mod]
    exact (Nat.add_le_add ihx ihy).trans H.1
  | @mul x y a b hx hy ihx ihy =>
    have H := pair_closed hc a b (x%m) (y%m) (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
      (lt_of_lt_of_le (pos hx) ihx) (lt_of_lt_of_le (pos hy) ihy)
    rw [Nat.mul_mod]
    exact (Nat.mul_le_mul ihx ihy).trans H.2
#print axioms bound
end PeriodicMasked
