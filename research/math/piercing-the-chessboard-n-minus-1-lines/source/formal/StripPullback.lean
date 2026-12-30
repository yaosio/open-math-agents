-- Unit-box strip transversality is monotone under coordinate expansion.
-- Pull an arbitrary linear normal back through the expansion. The L1
-- width can only grow, so every covering obstruction survives expansion.
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace StripPullback

variable {ι F : Type*} [Fintype ι] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def width (a : ι → F) : F := ∑ i, |a i|

def dotdiff (a p q : ι → F) : F := ∑ i, a i * (p i - q i)

def expand (s p : ι → F) : ι → F := fun i => s i * p i

def Fits (S : Set (ι → F)) : Prop :=
  ∃ a : ι → F, 0 < width a ∧ ∀ p ∈ S, ∀ q ∈ S, dotdiff a p q < width a

theorem width_le_expanded {s a : ι → F} (hs : ∀ i, 1 ≤ s i) :
    width a ≤ width (expand s a) := by
  unfold width expand
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (le_trans zero_le_one (hs i))]
  simpa using mul_le_mul_of_nonneg_right (hs i) (abs_nonneg (a i))

theorem dotdiff_expand (s a p q : ι → F) :
    dotdiff a (expand s p) (expand s q) = dotdiff (expand s a) p q := by
  unfold dotdiff expand
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- If the expanded image admits a unit-box strip, the original set admits one.
This holds in any finite dimension, over every linearly ordered field. -/
theorem fits_of_expanded {s : ι → F} (hs : ∀ i, 1 ≤ s i) {S : Set (ι → F)}
    (h : Fits (expand s '' S)) : Fits S := by
  obtain ⟨a,ha,hfit⟩ := h
  refine ⟨expand s a, lt_of_lt_of_le ha (width_le_expanded hs), ?_⟩
  intro p hp q hq
  have H := hfit (expand s p) ⟨p,hp,rfl⟩ (expand s q) ⟨q,hq,rfl⟩
  rw [dotdiff_expand] at H
  exact lt_of_lt_of_le H (width_le_expanded hs)

/-- Every unit-box strip nontransversality witness remains a witness after
arbitrary coordinatewise expansion by factors at least one. -/
theorem not_fits_expanded {s : ι → F} (hs : ∀ i, 1 ≤ s i) {S : Set (ι → F)}
    (h : ¬ Fits S) : ¬ Fits (expand s '' S) :=
  fun h' => h (fits_of_expanded hs h')

/-- A family of m fitting strips covering S, represented by the sets
of points assigned to each strip. Overlap is allowed. -/
def Cover (m : ℕ) (S : Set (ι → F)) : Prop :=
  ∃ T : Fin m → Set (ι → F), (∀ p ∈ S, ∃ i, p ∈ T i) ∧ ∀ i, Fits (T i)

theorem fits_mono {S T : Set (ι → F)} (h : Fits T) (hsub : S ⊆ T) : Fits S := by
  obtain ⟨a,ha,hfit⟩ := h
  exact ⟨a,ha,fun p hp q hq => hfit p (hsub hp) q (hsub hq)⟩

/-- The strip covering number cannot decrease after coordinate expansion. -/
theorem cover_of_expanded {m : ℕ} {s : ι → F} (hs : ∀ i, 1 ≤ s i)
    {S : Set (ι → F)} (h : Cover m (expand s '' S)) : Cover m S := by
  obtain ⟨T,hcov,hfits⟩ := h
  refine ⟨fun i => expand s ⁻¹' (T i), ?_, ?_⟩
  · intro p hp
    obtain ⟨i,hi⟩ := hcov (expand s p) ⟨p,hp,rfl⟩
    exact ⟨i,hi⟩
  · intro i
    apply fits_of_expanded hs
    apply fits_mono (hfits i)
    rintro q ⟨p,hp,rfl⟩
    exact hp

end StripPullback
#print axioms StripPullback.fits_of_expanded
#print axioms StripPullback.cover_of_expanded
