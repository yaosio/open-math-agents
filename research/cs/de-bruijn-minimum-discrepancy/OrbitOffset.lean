import Lean

/-!
Rigidity for integer histogram offsets. A normalized potential of a
cycle-register word is its histogram plus an offset constant on the
cycle. If the pure-word orbit has zero offset and the discrepancy box
has width n, then all corrected histograms are nonnegative and sum n.
An orbit which can omit every coordinate therefore has zero offset.
-/
namespace OrbitOffset

open List

theorem sum_nonneg_offset (xs : List Int)
    (h : ∀ x, x ∈ xs → 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.sum_cons]
    have ha := h a (by simp)
    have hs : ∀ x, x ∈ xs → 0 ≤ x := fun x hx => h x (by simp [hx])
    have hi := ih hs
    omega

theorem zero_of_member_zero_sum (xs : List Int)
    (h : ∀ x, x ∈ xs → 0 ≤ x) (hz : xs.sum = 0)
    (x : Int) (hx : x ∈ xs) : x = 0 := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    have ha := h a (by simp)
    have hs : ∀ y, y ∈ xs → 0 ≤ y := fun y hy => h y (by simp [hy])
    have hn := sum_nonneg_offset xs hs
    simp only [List.sum_cons] at hz
    have haz : a = 0 := by omega
    have hsz : xs.sum = 0 := by omega
    rcases List.mem_cons.mp hx with he | hx
    · exact he.trans haz
    · exact ih hs hsz hx

variable {I S : Type} (order : List I) (H : S → I → Int)
  (q : I → Int) (n : Int)

-- The pure (constant-word) orbit fixes the lower limit of every singleton
-- range once its offset is normalized to zero.
theorem nonnegative_corrected_histogram
    (hpure : ∀ i, ∃ s : S, H s i = n)
    (hspan : ∀ (s : S) (i : I) (t : S), H t i = n →
      H t i - (H s i + q i) ≤ n) :
    ∀ s i, 0 ≤ H s i + q i := by
  intro s i
  obtain ⟨t, ht⟩ := hpure i
  have h := hspan s i t ht
  omega

-- Given the above nonnegativity, sparse rotation-invariant support makes
-- all coordinates of the constant correction nonnegative, hence zero.
theorem sparse_orbit_offset_zero
    (hcover : ∀ i, i ∈ order)
    (hzero : (order.map q).sum = 0)
    (hmissing : ∀ i, ∃ s : S, H s i = 0)
    (hviable : ∀ s i, 0 ≤ H s i + q i) :
    ∀ i, q i = 0 := by
  have hn : ∀ i, 0 ≤ q i := by
    intro i
    obtain ⟨s, hs⟩ := hmissing i
    have h := hviable s i
    omega
  have hlist : ∀ x, x ∈ order.map q → 0 ≤ x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hn i
  intro i
  apply zero_of_member_zero_sum (order.map q) hlist hzero
  exact List.mem_map.mpr ⟨i, hcover i, rfl⟩


-- If the source and destination orbit offsets are both zero, the
-- potential equation permits only the original cycle register edge.
theorem rigid_transition {A : Type} [DecidableEq A]
    (next chosen : A) (q₀ q₁ : A → Int)
    (h₀ : ∀ a, q₀ a = 0) (h₁ : ∀ a, q₁ a = 0)
    (hstep : ∀ a, q₁ a - q₀ a =
      (if a = next then 1 else 0) - (if a = chosen then 1 else 0)) :
    chosen = next := by
  by_cases he : chosen = next
  · exact he
  · have hne := he
    have h := hstep chosen
    simp [h₀, h₁, hne] at h

-- If every legal destination orbit of a root state is rigid and the
-- potential equation holds, an arc cannot leave the root orbit.
theorem rigid_root_no_exit {A V : Type} [DecidableEq A]
    (R : V → Prop) (reg : V → A → V) (next : V → A)
    (q : V → A → Int) (chosen : A) (s : V)
    (hs : R s)
    (hroot : ∀ v, R v → ∀ a, q v a = 0)
    (hreg : ∀ v, R v → R (reg v (next v)))
    (hneighbor : ∀ a, q (reg s chosen) a = 0)
    (hstep : ∀ a, q (reg s chosen) a - q s a =
      (if a = next s then 1 else 0) - (if a = chosen then 1 else 0)) :
    R (reg s chosen) := by
  have h := rigid_transition (next s) chosen (q s) (q (reg s chosen))
    (hroot s hs) hneighbor hstep
  rw [h]
  exact hreg s hs

end OrbitOffset

#print axioms OrbitOffset.sparse_orbit_offset_zero
#print axioms OrbitOffset.nonnegative_corrected_histogram
#print axioms OrbitOffset.rigid_root_no_exit
