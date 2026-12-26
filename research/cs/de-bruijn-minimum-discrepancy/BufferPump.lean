import Mathlib.Tactic
import Mathlib.Data.List.Basic
namespace BufferPump

variable {A : Type*}

/-- If one letter can commute past a block at the expense of becoming
    another letter, the entire block and the two letters are equal. -/
theorem commute_one (x y : A) (b : List A)
    (h : [x] ++ b = b ++ [y]) : x = y ∧ ∀ a ∈ b, a = x := by
  induction b with
  | nil => simpa using h
  | cons z b ih =>
    simp only [List.singleton_append, List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl,h⟩
    obtain ⟨e,H⟩ := ih (by simpa using h)
    exact ⟨e,by simpa using H⟩


theorem all_eq_replicate (x : A) (l : List A)
    (H : ∀ a ∈ l, a = x) : l = List.replicate l.length x := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    have hz : z = x := H z (by simp)
    have hl : l = List.replicate l.length x := ih (fun a ha => H a (by simp [ha]))
    conv_lhs => rw [hz,hl]
    simp [List.replicate_succ]

theorem commute_pump (x y : A) (b : List A)
    (h : [x] ++ b = b ++ [y]) (n : Nat) :
    List.replicate n x ++ b = b ++ List.replicate n y := by
  obtain ⟨e,H⟩ := commute_one x y b h
  subst y
  have hc := all_eq_replicate x b H
  conv_lhs => rw [hc]
  conv_rhs => rw [hc]
  rw [←List.replicate_add,←List.replicate_add,Nat.add_comm]

/-- Equality of one-letter insertions implies equality of arbitrary
    repeated insertions, provided the underlying unpadded lists coincide. -/
theorem pump_insert_equal
    (a b c d : List A) (x y : A)
    (h : a ++ b = c ++ d)
    (h1 : a ++ [x] ++ b = c ++ [y] ++ d) (n : Nat) :
    a ++ List.replicate n x ++ b = c ++ List.replicate n y ++ d := by
  induction a generalizing b c d with
  | nil =>
    simp only [List.nil_append] at h h1 ⊢
    subst b
    have q : [x] ++ c = c ++ [y] := List.append_cancel_right (by simpa only [List.append_assoc] using h1)
    simpa only [List.append_assoc] using congrArg (· ++ d) (commute_pump x y c q n)
  | cons z a ih =>
    cases c with
    | nil =>
      simp only [List.nil_append] at h h1 ⊢
      subst d
      have q : [y] ++ (z::a) = (z::a) ++ [x] := List.append_cancel_right (by simpa only [List.append_assoc] using h1.symm)
      simpa only [List.append_assoc] using congrArg (· ++ b) (commute_pump y x (z::a) q n).symm
    | cons t c =>
      simp only [List.cons_append,List.cons.injEq] at h h1 ⊢
      exact ⟨h.1,ih b c d h.2 h1.2⟩
end BufferPump
#print axioms BufferPump.commute_one
#print axioms BufferPump.pump_insert_equal
