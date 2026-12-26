import Mathlib.Tactic
import Mathlib.Data.Finset.Card
namespace ReservoirTransfer

variable {A : Type*} [DecidableEq A]
def token (a : A) : A → Int := fun x => if x = a then 1 else 0

/-- Updating a window and its reservoir depends on the emitted head but
    not on the newly appended letter. -/
theorem step (next : A → A) (head append : A)
    (h h' z z' : A → Int)
    (hw : ∀ a, h' a = h a - token head a + token append a)
    (hz : ∀ a, z' a = z a + token (next head) a - token append a) :
    ∀ a, h' a + z' a = h a + z a + token (next head) a - token head a := by
  intro a
  rw [hw, hz]
  ring

/-- The window pairs at two switchable edges (same tails) remain valid
    under the swapped successors when their buffers differ by the
    indicated one-token transfer. -/
theorem swap (next : A → A) (a b : A) (za zb : A → Int)
    (h : ∀ x, zb x = za x + token (next a) x - token (next b) x) :
    (∀ x, zb x = za x + token (next a) x - token (next b) x) ∧
    (∀ x, za x = zb x + token (next b) x - token (next a) x) := by
  refine ⟨h, ?_⟩
  intro x
  rw [h]
  ring

/-- The transfer condition is independent of the original append letters.
    Hence the same endpoint can be reused in a later join of distinct
    cycles: its buffer and head never change. -/
theorem arbitrary_swap (next : A → A) (a b c d : A)
    (za zb zc zd : A → Int)
    (hc : ∀ x, zc x = za x + token (next a) x - token c x)
    (hd : ∀ x, zd x = zb x + token (next b) x - token d x)
    (h : ∀ x, zb x = za x + token (next a) x - token (next b) x) :
    (∀ x, zd x = za x + token (next a) x - token d x) ∧
    (∀ x, zc x = zb x + token (next b) x - token c x) := by
  constructor
  · intro x
    rw [hd, h]
    ring
  · intro x
    rw [hc, h]
    ring

variable [Fintype A]

/-- For the one-per-letter buffer, every nonpure window admits a
    constant-buffer placement: singleton counts use [0,n], and every
    larger interval uses the trivial interval [size,size+n]. -/
theorem uniform_nonpure (h : A → Nat) (n : Nat)
    (total : ∑ a, h a = n) (nonpure : ∀ a, h a < n)
    (I : Finset A) :
    (I.card = 1 → (∑ a ∈ I, (h a + 1)) ≤ n) ∧
      I.card ≤ (∑ a ∈ I, (h a + 1)) ∧
      (∑ a ∈ I, (h a + 1)) ≤ I.card + n := by
  have hsum : ∑ a ∈ I, h a ≤ n := by
    rw [←total]
    exact Finset.sum_le_sum_of_subset I.subset_univ
  have hone : (∑ _a ∈ I, (1 : Nat)) = I.card := by simp
  rw [Finset.sum_add_distrib, hone]
  refine ⟨?_, by omega, by omega⟩
  intro hcard
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  rw [ha]
  simp
  exact nonpure a

end ReservoirTransfer
#print axioms ReservoirTransfer.step
#print axioms ReservoirTransfer.swap
#print axioms ReservoirTransfer.uniform_nonpure

#print axioms ReservoirTransfer.arbitrary_swap
