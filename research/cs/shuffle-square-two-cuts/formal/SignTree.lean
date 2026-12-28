import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic

open Finset
namespace SignCertificate

variable {ι : Type*} [Fintype ι]
def dot (f x : ι → ℤ) : ℤ := ∑ i, f i * x i

/-- A positive integer combination of known nonnegative rows certifies
a new row without computing vertices or the geometry of a cone. -/
theorem nonneg_of_combo {κ : Type*} [Fintype κ]
    (f x : ι → ℤ) (g : κ → ι → ℤ) (c : κ → ℕ) (d : ℕ) (hd : 0 < d)
    (he : ∀ j, ∑ i, (c i : ℤ) * g i j = (d : ℤ) * f j)
    (hg : ∀ i, 0 ≤ dot (g i) x) : 0 ≤ dot f x := by
  have hsum : 0 ≤ ∑ i, (c i : ℤ) * dot (g i) x :=
    sum_nonneg fun i _ => mul_nonneg (Int.ofNat_nonneg _) (hg i)
  have heq : (∑ i, (c i : ℤ) * dot (g i) x) = (d : ℤ) * dot f x := by
    unfold dot
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,he]
  rw [heq] at hsum
  have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
  exact nonneg_of_mul_nonneg_right hsum hd'

/-- A branch chooses one of two opposite linear inequalities; a leaf
requires a finite list of row inequalities. -/
inductive Tree (ι : Type*) where
  | leaf (rows : List (ι → ℤ))
  | split (f : ι → ℤ) (yes no : Tree ι)

def eval (x : ι → ℤ) : Tree ι → List (ι → ℤ)
  | .leaf rows => rows
  | .split f yes no => if 0 ≤ dot f x then eval x yes else eval x no

/-- The semantic invariant that a row has been certified by the path. -/
def Follows (path : List (ι → ℤ)) (f : ι → ℤ) : Prop :=
  ∀ x : ι → ℤ, (∀ g ∈ path, 0 ≤ dot g x) → 0 ≤ dot f x

def Valid (path : List (ι → ℤ)) : Tree ι → Prop
  | .leaf rows => ∀ f ∈ rows, Follows path f
  | .split f yes no => Valid (f :: path) yes ∧ Valid ((fun i => - f i) :: path) no

theorem dot_neg (f x : ι → ℤ) : dot (fun i => -f i) x = - dot f x := by
  simp [dot,neg_mul]

/-- Any verified finite sign-splitting tree covers *all* inputs that
satisfy the initial forms, including every boundary point. -/
theorem sound (x : ι → ℤ) (T : Tree ι) (path : List (ι → ℤ))
    (hT : Valid path T) (hx : ∀ f ∈ path, 0 ≤ dot f x) :
    ∀ row ∈ eval x T, 0 ≤ dot row x := by
  induction T generalizing path with
  | leaf rows =>
    exact fun row h => hT row h x hx
  | split f yes no ihY ihN =>
    unfold eval
    split_ifs with h
    · apply ihY (f::path) hT.1
      intro g hg
      rcases List.mem_cons.mp hg with rfl|hg
      · exact h
      · exact hx g hg
    · apply ihN ((fun i => -f i)::path) hT.2
      intro g hg
      rcases List.mem_cons.mp hg with rfl|hg
      · rw [dot_neg]
        omega
      · exact hx g hg

#print axioms nonneg_of_combo
#print axioms sound
end SignCertificate
