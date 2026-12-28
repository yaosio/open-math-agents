import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Defs
import Lean.Elab.Tactic.Omega

namespace CrossOrder

variable {ι κ μ : Type*}

/-- A directed graph of strict cross-coordinate comparisons. -/
def Cross (E : ι → κ → Prop) (x : ι → ℕ) (y : κ → ℕ) : Prop :=
  ∀ i j, E i j → x i < y j

/-- Every edge admits a two-edge factorization. -/
def Factors (E : ι → ι → Prop) : Prop :=
  ∀ i j, E i j → ∃ k, E i k ∧ E k j

/-- Composition of constraints gives an exact characterization, not just a sufficient rule. -/
theorem composition_iff (E : ι → κ → Prop) (F : κ → μ → Prop) (G : ι → μ → Prop) :
    (∀ x y z, Cross E x y → Cross F y z → Cross G x z) ↔
      (∀ i j, G i j → ∃ k, E i k ∧ F k j) := by
  classical
  constructor
  · intro t i j e
    by_contra h
    let x : ι → ℕ := fun a => if a = i then 2 else 0
    let y : κ → ℕ := fun a => if E i a then 3 else 1
    let z : μ → ℕ := fun a => if a = j then 2 else 4
    have hxy : Cross E x y := by
      intro a b hab
      by_cases ha : a = i
      · subst a
        simp [x, y, hab]
      · simp only [x, y, if_neg ha]
        split <;> omega
    have hyz : Cross F y z := by
      intro a b hab
      by_cases hb : b = j
      · subst b
        have hn : ¬ E i a := fun hia => h ⟨a, hia, hab⟩
        simp [y, z, hn]
      · simp [y, z, hb]
        split <;> omega
    have hxz := (t x y z hxy hyz) i j e
    simp [x, z] at hxz
  · intro h x y z hxy hyz i j e
    obtain ⟨k, hik, hkj⟩ := h i j e
    exact Nat.lt_trans (hxy i k hik) (hyz k j hkj)

theorem transitive_iff (E : ι → ι → Prop) :
    (∀ ⦃x y z⦄, Cross E x y → Cross E y z → Cross E x z) ↔ Factors E := by
  exact composition_iff E E E

/-- On natural-number tuples a nonempty factorizable graph cannot admit a self-loop. -/
theorem irreflexive_of_factors (E : ι → ι → Prop) (h : Factors E)
    (hne : ∃ i j, E i j) : (∀ x, ¬ Cross E x x) := by
  intro x hx
  let P : ℕ → Prop := fun n => ∃ i j, E i j ∧ x j - x i = n
  have hex : ∃ n, P n := by
    obtain ⟨i,j,e⟩ := hne
    exact ⟨x j - x i, i, j, e, rfl⟩
  classical
  obtain ⟨i,j,e,he⟩ := Nat.find_spec hex
  obtain ⟨k,hik,hkj⟩ := h i j e
  have h1 := hx i k hik
  have h2 := hx k j hkj
  have hmin : Nat.find hex ≤ x k - x i :=
    Nat.find_min' hex ⟨i,k,hik,rfl⟩
  omega

theorem strict_partial_order_iff (E : ι → ι → Prop) :
    ((∀ ⦃x y z⦄, Cross E x y → Cross E y z → Cross E x z) ∧ (∀ x, ¬ Cross E x x)) ↔
      Factors E ∧ (∃ i j, E i j) := by
  classical
  constructor
  · rintro ⟨ht,hi⟩
    refine ⟨(transitive_iff E).mp ht, ?_⟩
    by_contra hne
    exact hi (fun _ => 0) (fun i j e => False.elim (hne ⟨i,j,e⟩))
  · rintro ⟨ht,hn⟩
    exact ⟨(transitive_iff E).mpr ht, irreflexive_of_factors E ht hn⟩

/-- General linearly ordered values are allowed on finite coordinate sets. -/
theorem finite_irreflexive {α : Type*} [LinearOrder α] [Fintype ι]
    (E : ι → ι → Prop) (h : Factors E) (hne : ∃ i j, E i j) :
    ∀ x : ι → α, ¬ (∀ i j, E i j → x i < x j) := by
  classical
  intro x hx
  let S : ι → Finset ι := fun i => Finset.univ.filter (fun k => x k < x i)
  have hRank : Cross E (fun i => (S i).card) (fun i => (S i).card) := by
    intro i j e
    have hij := hx i j e
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro k hk
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 hij⟩
    · intro hs
      have hj : i ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hi : i ∈ S i := hs.symm ▸ hj
      exact (lt_irrefl _ (Finset.mem_filter.mp hi).2)
  exact irreflexive_of_factors E h hne _ hRank

/-- For monotone tuples, coordinate order supplies additional comparison steps.
    This is the exact analogue of composition_iff for sorted endpoints. -/
theorem sorted_composition_iff [LinearOrder ι] [LinearOrder κ] [LinearOrder μ]
    (E : ι → κ → Prop) (F : κ → μ → Prop) (G : ι → μ → Prop) :
    (∀ x y z, Monotone x → Monotone y → Monotone z →
      Cross E x y → Cross F y z → Cross G x z) ↔
      (∀ i j, G i j → ∃ a k l b, i ≤ a ∧ E a k ∧ k ≤ l ∧ F l b ∧ b ≤ j) := by
  classical
  constructor
  · intro t i j e
    by_contra h
    let x : ι → ℕ := fun a => if i ≤ a then 2 else 0
    let y : κ → ℕ := fun l => if ∃ a k, i ≤ a ∧ E a k ∧ k ≤ l then 3 else 1
    let z : μ → ℕ := fun b => if b ≤ j then 2 else 4
    have mx : Monotone x := by
      intro a b hab
      by_cases ha : i ≤ a
      · simp [x, ha, le_trans ha hab]
      · simp [x, ha]
    have my : Monotone y := by
      intro k l hkl
      by_cases hk : ∃ a b, i ≤ a ∧ E a b ∧ b ≤ k
      · obtain ⟨a,b,hia,eab,hbk⟩ := hk
        have hk : ∃ a b, i ≤ a ∧ E a b ∧ b ≤ k := ⟨a,b,hia,eab,hbk⟩
        have hl : ∃ a b, i ≤ a ∧ E a b ∧ b ≤ l := ⟨a,b,hia,eab,le_trans hbk hkl⟩
        simp only [y, if_pos hk, if_pos hl, le_refl]
      · simp only [y, if_neg hk]
        split <;> omega
    have mz : Monotone z := by
      intro a b hab
      by_cases hb : b ≤ j
      · simp [z, hb, le_trans hab hb]
      · simp [z, hb]
        split <;> omega
    have hxy : Cross E x y := by
      intro a k eak
      by_cases ha : i ≤ a
      · have hk : ∃ a b, i ≤ a ∧ E a b ∧ b ≤ k := ⟨a,k,ha,eak,le_rfl⟩
        simp only [x, y, if_pos ha, if_pos hk]
        omega
      · simp only [x, y, if_neg ha]
        split <;> omega
    have hyz : Cross F y z := by
      intro l b elb
      by_cases hb : b ≤ j
      · have hn : ¬ ∃ a k, i ≤ a ∧ E a k ∧ k ≤ l := by
          rintro ⟨a,k,hia,eak,hkl⟩
          exact h ⟨a,k,l,b,hia,eak,hkl,elb,hb⟩
        simp only [y,z,if_pos hb,if_neg hn]
        omega
      · simp only [y,z,if_neg hb]
        split <;> omega
    have hxz := t x y z mx my mz hxy hyz i j e
    simp [x,z] at hxz
  · intro h x y z mx my mz hxy hyz i j e
    obtain ⟨a,k,l,b,hia,eak,hkl,elb,hbj⟩ := h i j e
    exact lt_of_le_of_lt (mx hia)
      (lt_of_lt_of_le (lt_of_lt_of_le (hxy a k eak) (my hkl))
        (le_of_lt (lt_of_lt_of_le (hyz l b elb) (mz hbj))))

/-- Exact strict partial order test on all sorted natural tuples. -/
theorem sorted_strict_order_iff [LinearOrder ι] (E : ι → ι → Prop) :
    ((∀ x y z, Monotone x → Monotone y → Monotone z →
      Cross E x y → Cross E y z → Cross E x z) ∧
      (∀ x, Monotone x → ¬ Cross E x x)) ↔
      ((∀ i j, E i j → ∃ a k l b, i ≤ a ∧ E a k ∧ k ≤ l ∧ E l b ∧ b ≤ j) ∧
        (∃ i j, E i j)) := by
  classical
  constructor
  · rintro ⟨ht,hi⟩
    refine ⟨(sorted_composition_iff E E E).mp ht, ?_⟩
    by_contra hne
    exact hi (fun _ => 0) (fun _ _ _ => le_rfl) (fun i j e => False.elim (hne ⟨i,j,e⟩))
  · rintro ⟨h,hne⟩
    refine ⟨(sorted_composition_iff E E E).mpr h, ?_⟩
    intro x mx hx
    let P : ℕ → Prop := fun n => ∃ i j, E i j ∧ x j - x i = n
    have hex : ∃ n, P n := by
      obtain ⟨i,j,e⟩ := hne
      exact ⟨x j - x i, i,j,e,rfl⟩
    obtain ⟨i,j,e,he⟩ := Nat.find_spec hex
    obtain ⟨a,k,l,b,hia,eak,hkl,elb,hbj⟩ := h i j e
    have h1 := mx hia
    have h2 := hx a k eak
    have h3 := mx hkl
    have h4 := hx l b elb
    have h5 := mx hbj
    have hmin : Nat.find hex ≤ x k - x a :=
      Nat.find_min' hex ⟨a,k,eak,rfl⟩
    omega

/-- For finite ordered coordinates, the composition rule simplifies:
    every comparison is implied by a comparison pointing backward
    (including a diagonal comparison). -/
theorem finite_sorted_factor_iff {n : ℕ} (E : Fin n → Fin n → Prop) :
    (∀ i j, E i j → ∃ a k l b, i ≤ a ∧ E a k ∧ k ≤ l ∧ E l b ∧ b ≤ j) ↔
    (∀ i j, E i j → ∃ a b, i ≤ a ∧ E a b ∧ b ≤ a ∧ b ≤ j) := by
  classical
  constructor
  · intro h i j e
    by_contra hn
    let P : ℕ → Prop := fun r =>
      ∃ a b : Fin n, i ≤ a ∧ E a b ∧ b ≤ j ∧ b.val - a.val = r
    have hex : ∃ r, P r := ⟨j.val-i.val,i,j,le_rfl,e,le_rfl,rfl⟩
    obtain ⟨a,b,hia,eab,hbj,he⟩ := Nat.find_spec hex
    have hab : a < b := lt_of_not_ge (fun hba => hn ⟨a,b,hia,eab,hba,hbj⟩)
    obtain ⟨c,k,l,d,hac,eck,hkl,eld,hdb⟩ := h a b eab
    have hic := le_trans hia hac
    have hdj := le_trans hdb hbj
    have hkb : k ≤ b := by
      by_contra hkb
      have hbl : b < l := lt_of_lt_of_le (lt_of_not_ge hkb) hkl
      exact hn ⟨l,d,le_trans hia (le_trans (le_of_lt hab) (le_of_lt hbl)),
        eld,le_trans hdb (le_of_lt hbl),hdj⟩
    have hkj := le_trans hkb hbj
    have hck : c < k := lt_of_not_ge (fun hkc => hn ⟨c,k,hic,eck,hkc,hkj⟩)
    have hil := le_trans hic (le_trans (le_of_lt hck) hkl)
    have hld : l < d := lt_of_not_ge (fun hdl => hn ⟨l,d,hil,eld,hdl,hdj⟩)
    have hmin : Nat.find hex ≤ k.val - c.val :=
      Nat.find_min' hex ⟨c,k,hic,eck,hkj,rfl⟩
    omega
  · intro h i j e
    obtain ⟨a,b,hia,eab,hba,hbj⟩ := h i j e
    exact ⟨a,b,a,b,hia,eab,hba,eab,hbj⟩

/-- The backward edges alone determine every valid conjunction on sorted tuples. -/
theorem finite_sorted_strict_iff {n : ℕ} (E : Fin n → Fin n → Prop) :
    ((∀ x y z, Monotone x → Monotone y → Monotone z →
      Cross E x y → Cross E y z → Cross E x z) ∧
      (∀ x, Monotone x → ¬ Cross E x x)) ↔
      ((∀ i j, E i j → ∃ a b, i ≤ a ∧ E a b ∧ b ≤ a ∧ b ≤ j) ∧
        (∃ i j, E i j)) := by
  rw [sorted_strict_order_iff, finite_sorted_factor_iff]

/-- A valid sorted conjunction is exactly the conjunction of its backward edges. -/
theorem sorted_drop_forward {n : ℕ} (E : Fin n → Fin n → Prop)
    (h : ∀ i j, E i j → ∃ a b, i ≤ a ∧ E a b ∧ b ≤ a ∧ b ≤ j)
    (x y : Fin n → ℕ) (mx : Monotone x) (my : Monotone y) :
    Cross E x y ↔ Cross (fun a b => E a b ∧ b ≤ a) x y := by
  constructor
  · intro hxy a b e
    exact hxy a b e.1
  · intro hxy i j e
    obtain ⟨a,b,hia,eab,hba,hbj⟩ := h i j e
    exact lt_of_le_of_lt (mx hia) (lt_of_lt_of_le (hxy a b ⟨eab,hba⟩) (my hbj))

end CrossOrder
