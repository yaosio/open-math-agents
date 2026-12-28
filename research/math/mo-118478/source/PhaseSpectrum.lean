import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs


namespace ShortestCycle

variable {V : Type*}

def Closed (E : V → V → Prop) (k : ℕ) : Prop :=
  0 < k ∧ ∃ f : ℕ → V, f k = f 0 ∧ ∀ i < k, E (f i) (f (i+1))

theorem closed_exists [Finite V] [Nonempty V] (E : V → V → Prop)
    (hout : ∀ v, ∃ w, E v w) : ∃ k, Closed E k := by
  classical
  choose g hg using hout
  let x : ℕ → V := Nat.rec (Classical.choice ‹Nonempty V›) (fun _ v => g v)
  have hx (i : ℕ) : E (x i) (x (i+1)) := hg (x i)
  obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite x
  have go (a b : ℕ) (hab : a < b) (e : x a = x b) : ∃ k, Closed E k := by
    refine ⟨b-a, by omega, fun t => x (a+t), ?_, ?_⟩
    · change x (a+(b-a)) = x (a+0)
      rw [show a+(b-a)=b by omega, Nat.add_zero]
      exact e.symm
    · intro t ht
      simpa only [Nat.add_assoc] using hx (a+t)
  rcases lt_or_gt_of_ne hij with h | h
  · exact go i j h heq
  · exact go j i h heq.symm

/-- A minimal positive closed walk visits distinct vertices, except for the closing step. -/
theorem minimal_injective {E : V → V → Prop} {k : ℕ} (f : ℕ → V)
    (hedge : ∀ i < k, E (f i) (f (i+1)))
    (hmin : ∀ l, Closed E l → k ≤ l) :
    Function.Injective (fun i : Fin k => f i.val) := by
  intro i j heq
  by_contra hne
  have go (a b : Fin k) (hab : a.val < b.val) (e : f a.val = f b.val) : False := by
    have H : Closed E (b.val-a.val) := by
      refine ⟨by omega, fun t => f (a.val+t), ?_, ?_⟩
      · change f (a.val+(b.val-a.val)) = f (a.val+0)
        rw [show a.val+(b.val-a.val)=b.val by omega,Nat.add_zero]
        exact e.symm
      · intro t ht
        simpa only [Nat.add_assoc] using hedge (a.val+t) (by omega)
    have h := hmin _ H
    omega
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hv with h | h
  · exact go i j h heq
  · exact go j i h heq.symm

/-- No extra edge can join vertices of a shortest closed walk. -/
theorem minimal_edge {E : V → V → Prop} {k : ℕ} (f : ℕ → V) (_hpos : 0 < k)
    (hc : f k = f 0) (hedge : ∀ i < k, E (f i) (f (i+1)))
    (hmin : ∀ l, Closed E l → k ≤ l)
    (i j : Fin k) (e : E (f i.val) (f j.val)) :
    j.val = i.val+1 ∨ (i.val+1=k ∧ j.val=0) := by
  by_contra hwrong
  by_cases hji : j.val ≤ i.val
  · let l := i.val-j.val+1
    let g : ℕ → V := fun t => if t < l then f (j.val+t) else f j.val
    have hp : 0 < l := by dsimp [l]; omega
    have hlk : l < k := by dsimp [l]; omega
    have H : Closed E l := by
      refine ⟨hp,g,?_ ,?_⟩
      · simp [g,hp]
      · intro t ht
        by_cases hnext : t+1 < l
        · simp only [g, if_pos ht, if_pos hnext]
          simpa [Nat.add_assoc] using hedge (j.val+t) (by dsimp [l] at *; omega)
        · simp only [g, if_pos ht, if_neg hnext]
          have hidx : j.val+t=i.val := by dsimp [l] at *; omega
          rw [hidx]
          exact e
    exact (not_le_of_gt hlk) (hmin _ H)
  · let d := j.val-i.val-1
    let l := k-d
    let g : ℕ → V := fun t => if t ≤ i.val then f t else f (t+d)
    have hd : 0 < d := by dsimp [d]; omega
    have hp : 0 < l := by dsimp [l,d]; omega
    have hlk : l < k := by dsimp [l]; omega
    have hi : i.val < l := by dsimp [l,d]; omega
    have H : Closed E l := by
      refine ⟨hp,g,?_ ,?_⟩
      · simp only [g, if_neg (not_le_of_gt hi), if_pos (Nat.zero_le _)]
        rw [show l+d=k by dsimp [l,d]; omega,hc]
      · intro t ht
        by_cases hti : t ≤ i.val
        · by_cases hti' : t+1 ≤ i.val
          · simp only [g, if_pos hti, if_pos hti']
            exact hedge t (lt_trans ht hlk)
          · simp only [g, if_pos hti, if_neg hti']
            have ht' : t=i.val := by omega
            have hidx : t+1+d=j.val := by dsimp [d]; omega
            rw [ht',show i.val+1+d=j.val by rw [← ht']; exact hidx]
            exact e
        · simp only [g, if_neg hti, if_neg (show ¬ t+1 ≤ i.val by omega)]
          have ht' : t+d < k := by dsimp [l,d] at *; omega
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hedge (t+d) ht'
    exact (not_le_of_gt hlk) (hmin _ H)

theorem rotate_cases {k : ℕ} (i : Fin k) :
    ((finRotate k i).val = i.val+1 ∧ i.val+1<k) ∨
    ((finRotate k i).val=0 ∧ i.val+1=k) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [coe_finRotate]
    by_cases hi : i = Fin.last k
    · right
      simp [hi]
    · left
      have hv : i.val < k := Fin.val_lt_last hi
      simp only [if_neg hi, true_and]
      omega

theorem minimal_cycle_matrix {K : Type*} [Field K] [Fintype V] [DecidableEq V]
    [Nonempty V] (A : Matrix V V K) (hd : A.det ≠ 0)
    (hminor : ∀ k : ℕ, 0 < k → k < Fintype.card V →
      ∀ e : Fin k → V, Function.Injective e → (A.submatrix e e).det = 0) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      ∀ i j, A (e j) (e i) ≠ 0 ↔ j = finRotate (Fintype.card V) i := by
  classical
  let E : V → V → Prop := fun v w => A w v ≠ 0
  have hout : ∀ v, ∃ w, E v w := by
    intro v
    by_contra h
    apply hd
    apply Matrix.det_eq_zero_of_column_eq_zero v
    intro w
    by_contra hne
    exact h ⟨w,hne⟩
  have hex := closed_exists E hout
  let k := Nat.find hex
  obtain ⟨hp,f,hc,he⟩ := Nat.find_spec hex
  have hmin : ∀ l, Closed E l → k ≤ l := fun l hl => Nat.find_min' hex hl
  change 0 < k at hp
  change f k = f 0 at hc
  change ∀ i < k, E (f i) (f (i+1)) at he
  let emb : Fin k → V := fun i => f i.val
  have hinj : Function.Injective emb := minimal_injective f he hmin
  have hrot (i j : Fin k) : A (emb j) (emb i) ≠ 0 ↔ j = finRotate k i := by
    constructor
    · intro h
      have h' := minimal_edge f hp hc he hmin i j h
      apply Fin.ext
      rcases rotate_cases i with h1 | h1 <;> omega
    · rintro rfl
      change E (f i.val) (f (finRotate k i).val)
      rcases rotate_cases i with ⟨hv,_⟩ | ⟨hv,hi⟩
      · rw [hv]
        exact he i.val i.isLt
      · have hlast := he i.val i.isLt
        rw [hi,hc] at hlast
        simpa only [hv] using hlast
  let B := A.submatrix emb emb
  have hB : B.det ≠ 0 := by
    rw [Matrix.det_apply']
    rw [Finset.sum_eq_single (finRotate k)]
    · have prodne : (∏ i : Fin k, B (finRotate k i) i) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro i _
        exact (hrot i (finRotate k i)).mpr rfl
      rcases Int.units_eq_one_or (Equiv.Perm.sign (finRotate k)) with hs | hs <;> simpa [hs] using prodne
    · intro σ _ hne
      have hx : ∃ i, σ i ≠ finRotate k i := by
        by_contra h
        apply hne
        apply Equiv.ext
        intro i
        by_contra hh
        exact h ⟨i,hh⟩
      obtain ⟨i,hi⟩ := hx
      have hz : B (σ i) i = 0 := by
        by_contra h
        exact hi ((hrot i (σ i)).mp h)
      have hpz : (∏ j : Fin k, B (σ j) j) = 0 :=
        Finset.prod_eq_zero (f := fun j : Fin k => B (σ j) j) (Finset.mem_univ i) hz
      rw [hpz,mul_zero]
    · simp
  have hk : k ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective emb hinj
  have hEq : k = Fintype.card V := by
    by_contra hne
    exact hB (hminor k hp (by omega) emb hinj)
  have hbij : Function.Bijective emb :=
    (Fintype.bijective_iff_injective_and_card emb).mpr ⟨hinj,by simpa using hEq⟩
  have H : ∃ e : Fin k ≃ V, ∀ i j, A (e j) (e i) ≠ 0 ↔ j = finRotate k i :=
    ⟨Equiv.ofBijective emb hbij,hrot⟩
  rw [← hEq]
  exact H

end ShortestCycle


namespace SignCube

variable {V K : Type*} [DecidableEq V] [Field K] [CharZero K]

def ev (B : Finset (Finset V)) (c : Finset V → K) (d : V → K) : K :=
  ∑ s ∈ B, c s * ∏ i ∈ s, d i

omit [CharZero K] in
private theorem product_update_of_mem (d : V → K) (s : Finset V) (x : V)
    (hx : x ∈ s) (t : K) :
    (∏ i ∈ s, Function.update d x t i) = t * ∏ i ∈ s.erase x, d i := by
  rw [← Finset.mul_prod_erase (f := Function.update d x t) s hx]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _

omit [CharZero K] in
private theorem product_update_of_notMem (d : V → K) (s : Finset V) (x : V)
    (hx : x ∉ s) (t : K) :
    (∏ i ∈ s, Function.update d x t i) = ∏ i ∈ s, d i := by
  apply Finset.prod_congr rfl
  intro i hi
  apply Function.update_of_ne
  rintro rfl
  exact hx hi

omit [CharZero K] in
/-- Each variable enters multilinearly; replacing it with zero is averaging the signs. -/
theorem average (B : Finset (Finset V)) (c : Finset V → K) (d : V → K) (x : V) :
    ev B c (Function.update d x 1) + ev B c (Function.update d x (-1)) =
      2 * ev B c (Function.update d x 0) := by
  unfold ev
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hx : x ∈ s
  · simp only [product_update_of_mem d s x hx]
    ring
  · simp only [product_update_of_notMem d s x hx]
    ring

/-- A polynomial which is multilinear in all variables and vanishes on the sign cube
    also vanishes when any of those coordinates are zero. -/
theorem vanishes_zero_allowed (B : Finset (Finset V)) (c : Finset V → K)
    (H : ∀ d : V → K, (∀ i, d i = 1 ∨ d i = -1) → ev B c d = 0)
    (Z : Finset V) (d : V → K)
    (hd : ∀ i, if i ∈ Z then d i = 0 else d i = 1 ∨ d i = -1) :
    ev B c d = 0 := by
  induction Z using Finset.induction_on generalizing d with
  | empty =>
    apply H
    intro i
    simpa using hd i
  | @insert x Z hnot ih =>
    have Hpos : ev B c (Function.update d x 1) = 0 := by
      apply ih
      intro i
      by_cases heq : i = x
      · subst i
        simp [hnot]
      · have h := hd i
        simpa [heq, Function.update_of_ne heq] using h
    have Hneg : ev B c (Function.update d x (-1)) = 0 := by
      apply ih
      intro i
      by_cases heq : i = x
      · subst i
        simp [hnot]
      · have h := hd i
        simpa [heq, Function.update_of_ne heq] using h
    have hdx : d x = 0 := by
      have h := hd x
      simpa using h
    have hup : Function.update d x 0 = d := by
      funext i
      by_cases heq : i = x
      · subst i
        simp [hdx]
      · simp [Function.update_of_ne heq]
    have h := average B c d x
    rw [Hpos,Hneg,hup,zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

/-- On all k-subsets the sign cube test isolates each coefficient. -/
theorem isolate [Fintype V] (c : Finset V → K) (k : ℕ)
    (H : ∀ d : V → K, (∀ i, d i = 1 ∨ d i = -1) →
      ev (Finset.univ.powersetCard k) c d = 0)
    (T : Finset V) (hT : T.card = k) : c T = 0 := by
  classical
  let d : V → K := fun i => if i ∈ T then 1 else 0
  have h := vanishes_zero_allowed (Finset.univ.powersetCard k) c H (Finset.univ \ T) d
    (by intro i; by_cases hi : i ∈ T <;> simp [d,hi])
  unfold ev at h
  rw [Finset.sum_eq_single T] at h
  · have hprod : (∏ i ∈ T, d i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp [d,hi]
    simpa [hprod] using h
  · intro s hs hne
    have hcard := (Finset.mem_powersetCard.mp hs).2
    have hnsub : ¬ s ⊆ T := by
      intro hsub
      apply hne
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨i,hi,hit⟩ := Finset.not_subset.mp hnsub
    have h0 : d i = 0 := by simp [d,hit]
    rw [Finset.prod_eq_zero hi h0,mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T,hT⟩))

open Matrix

omit [CharZero K] in
theorem minor_diag_mul [Fintype V] (A : Matrix V V K) (d : V → K) (s : Finset V) :
    ((Matrix.diagonal d * A).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
      (∏ i ∈ s, d i) * (A.submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det := by
  classical
  have hm : (Matrix.diagonal d * A).submatrix (Subtype.val : s → V) (Subtype.val : s → V) =
      Matrix.diagonal (fun i : s => d i.val) *
        A.submatrix (Subtype.val : s → V) (Subtype.val : s → V) := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [hm, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_coe_sort]

/-- All proper principal minors vanish if the intermediate characteristic coefficients
    vanish on just the diagonal sign matrices. -/
theorem principal_minors [Fintype V] (A : Matrix V V K)
    (H : ∀ d : V → K, (∀ i, d i = 1 ∨ d i = -1) →
      ∀ k : ℕ, 0 < k → k < Fintype.card V →
        (Matrix.diagonal d * A).charpoly.coeff (Fintype.card V - k) = 0)
    (k : ℕ) (hk : 0 < k) (hkn : k < Fintype.card V)
    (e : Fin k → V) (he : Function.Injective e) :
    (A.submatrix e e).det = 0 := by
  classical
  let c : Finset V → K := fun s => (A.submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det
  have H' : ∀ d : V → K, (∀ i, d i = 1 ∨ d i = -1) →
      ev (Finset.univ.powersetCard k) c d = 0 := by
    intro d hd
    have hz := H d hd k hk hkn
    rw [Matrix.charpoly_coeff_eq_sum_minors _ k hkn.le] at hz
    have hv := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    unfold ev
    rw [← hv]
    apply Finset.sum_congr rfl
    intro s hs
    rw [minor_diag_mul]
    exact mul_comm _ _
  let S := Finset.univ.image e
  have hS : S.card = k := by
    simp [S,Finset.card_image_of_injective _ he]
  have hdet := isolate c k H' S hS
  let f : Fin k → S := fun i => ⟨e i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hi : Function.Injective f := fun i j h => he (congrArg Subtype.val h)
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,by simpa using hS.symm⟩
  let g := Equiv.ofBijective f hb
  have hm := Matrix.det_submatrix_equiv_self g
    (A.submatrix (Subtype.val : S → V) (Subtype.val : S → V))
  change (A.submatrix e e).det = c S at hm
  exact hm.trans hdet

end SignCube

namespace PhaseSpectrum

open Matrix

variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K]

def CycleSupport (A : Matrix V V K) : Prop :=
  ∃ e : Fin (Fintype.card V) ≃ V,
    ∀ i j, A (e j) (e i) ≠ 0 ↔ j = finRotate (Fintype.card V) i

theorem proper_minor_of_cycle {A : Matrix V V K} (hA : CycleSupport A)
    (S : Finset V) (hp : 0 < S.card) (hlt : S.card < Fintype.card V) :
    (A.submatrix (Subtype.val : S → V) (Subtype.val : S → V)).det = 0 := by
  classical
  obtain ⟨e,he⟩ := hA
  let n := Fintype.card V
  let p := finRotate n
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hfix (i : Fin n) : p i ≠ i := by
    apply Equiv.Perm.mem_support.mp
    rw [show p = finRotate n from rfl, support_finRotate_of_le hn]
    exact Finset.mem_univ _
  by_contra hdet
  have hclosed (i : Fin n) (hi : e i ∈ S) : e (p i) ∈ S := by
    by_contra hnot
    apply hdet
    apply Matrix.det_eq_zero_of_column_eq_zero ⟨e i,hi⟩
    intro j
    by_contra h
    let j' := e.symm j.val
    have hj : e j' = j.val := e.apply_symm_apply _
    have h' : j' = p i := (he i j').mp (by simpa [hj] using h)
    apply hnot
    rw [← h',hj]
    exact j.property
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hp
  let i := e.symm v
  have hi : e i ∈ S := by simpa [i] using hv
  have hpow (r : ℕ) : e ((p ^ r) i) ∈ S := by
    induction r with
    | zero => simpa using hi
    | succ r ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact hclosed _ ih
  have hall (j : Fin n) : e j ∈ S := by
    have hcyc : p.IsCycle := isCycle_finRotate_of_le hn
    obtain ⟨r,_,hr⟩ := (hcyc.sameCycle (hfix i) (hfix j)).exists_pow_eq'
    rw [← hr]
    exact hpow r
  have hSuniv : S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    have hj := hall (e.symm j)
    simpa using hj
  rw [hSuniv,Finset.card_univ] at hlt
  omega

/-- A weighted cyclic permutation has no intermediate characteristic coefficient,
    even after arbitrary diagonal row weights, including zero. -/
theorem diagonal_coeff_of_cycle {A : Matrix V V K} (hA : CycleSupport A)
    (d : V → K) (k : ℕ) (hk : 0 < k) (hkn : k < Fintype.card V) :
    (Matrix.diagonal d * A).charpoly.coeff (Fintype.card V-k) = 0 := by
  classical
  rw [Matrix.charpoly_coeff_eq_sum_minors _ k hkn.le]
  have hz : (∑ s ∈ Finset.univ.powersetCard k,
      ((Matrix.diagonal d * A).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rw [SignCube.minor_diag_mul]
    have hcard := (Finset.mem_powersetCard.mp hs).2
    rw [proper_minor_of_cycle hA s (by omega) (by omega), mul_zero]
  rw [hz,mul_zero]

/-- Complete algebraic classification, with only the finite sign cube as input.
    The invertible matrix must be a weighted Hamiltonian cycle. -/
theorem sign_coeff_iff_cycle [CharZero K] [Nonempty V] (A : Matrix V V K)
    (hd : A.det ≠ 0) :
    (∀ d : V → K, (∀ i, d i = 1 ∨ d i = -1) →
      ∀ k : ℕ, 0 < k → k < Fintype.card V →
        (Matrix.diagonal d * A).charpoly.coeff (Fintype.card V-k) = 0) ↔ CycleSupport A := by
  constructor
  · intro H
    exact ShortestCycle.minimal_cycle_matrix A hd (SignCube.principal_minors A H)
  · intro H d _ k hk hkn
    exact diagonal_coeff_of_cycle H d k hk hkn

open Polynomial

/-- Zero intermediate coefficients determine the entire monic polynomial. -/
theorem charpoly_binomial_iff [Nonempty V] (B : Matrix V V K) :
    (∀ k : ℕ, 0 < k → k < Fintype.card V →
        B.charpoly.coeff (Fintype.card V-k) = 0) ↔
      B.charpoly = X ^ Fintype.card V + C (B.charpoly.coeff 0) := by
  have hn : 0 < Fintype.card V := Fintype.card_pos
  constructor
  · intro H
    ext m
    rw [Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_C]
    by_cases h0 : m = 0
    · subst m
      simp [Nat.ne_of_lt hn]
    · by_cases hn' : m = Fintype.card V
      · subst m
        have hm := B.charpoly_monic.leadingCoeff
        simpa [Polynomial.leadingCoeff, Nat.ne_of_gt hn] using hm
      · by_cases hl : m < Fintype.card V
        · have hh := H (Fintype.card V-m) (by omega) (by omega)
          rw [show Fintype.card V-(Fintype.card V-m)=m by omega] at hh
          simp [h0,hn',hh]
        · have hh : B.charpoly.coeff m = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using (show Fintype.card V < m by omega))
          simp [h0,hn',hh]
  · intro H k hk hkn
    rw [H,Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_C]
    have h1 : Fintype.card V-k ≠ 0 := by omega
    have h2 : Fintype.card V-k ≠ Fintype.card V := by omega
    simp [h1,h2]

/-- Checking signs only suffices for the binomial characterization. -/
theorem sign_binomial_iff_cycle [CharZero K] [Nonempty V] (A : Matrix V V K)
    (hd : A.det ≠ 0) :
    (∀ d : V → K, (∀ i, d i = 1 ∨ d i = -1) →
      ∃ c : K, (Matrix.diagonal d * A).charpoly = X ^ Fintype.card V + C c) ↔
      CycleSupport A := by
  constructor
  · intro H
    apply (sign_coeff_iff_cycle A hd).mp
    intro d hsign k hk hkn
    obtain ⟨c,h⟩ := H d hsign
    rw [h,Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_C]
    have h1 : Fintype.card V-k ≠ 0 := by omega
    have h2 : Fintype.card V-k ≠ Fintype.card V := by omega
    simp [h1,h2]
  · intro H d _
    refine ⟨_, (charpoly_binomial_iff _).mp (fun k hk hkn => diagonal_coeff_of_cycle H d k hk hkn)⟩

theorem all_diagonal_binomial [Nonempty V] {A : Matrix V V K} (hA : CycleSupport A) (d : V → K) :
    (Matrix.diagonal d * A).charpoly =
      X ^ Fintype.card V + C ((Matrix.diagonal d * A).charpoly.coeff 0) :=
  (charpoly_binomial_iff _).mp (fun k hk hkn => diagonal_coeff_of_cycle hA d k hk hkn)

/-- Algebraic form of a rotated regular polygon of eigenvalues. -/
def PolygonSpectrum (B : Matrix V V K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∀ z : K, z ∈ spectrum K B ↔ z ^ Fintype.card V = c

theorem polygon_iff_binomial [CharZero K] [IsAlgClosed K] [Nonempty V]
    (B : Matrix V V K) (hB : B.det ≠ 0) :
    PolygonSpectrum B ↔ ∃ c : K, B.charpoly = X ^ Fintype.card V + C c := by
  classical
  have hn : 0 < Fintype.card V := Fintype.card_pos
  constructor
  · rintro ⟨c,hc,h⟩
    let p : K[X] := X ^ Fintype.card V - C c
    have hm : p.Monic := monic_X_pow_sub_C c (Nat.ne_of_gt hn)
    have hsep : p.Separable := separable_X_pow_sub_C c (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)) hc
    have hsub : p.roots ⊆ B.charpoly.roots := by
      intro z hz
      have hz' := (mem_roots hm.ne_zero).mp hz
      have ht : z ^ Fintype.card V = c := by
        simpa [p,IsRoot.def,sub_eq_zero] using hz'
      exact (mem_roots B.charpoly_monic.ne_zero).mpr
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mp ((h z).mpr ht))
    have hle : p.roots ≤ B.charpoly.roots :=
      (Multiset.le_iff_subset (Polynomial.nodup_roots hsep)).mpr hsub
    have hdvd := (IsAlgClosed.splits p).dvd_of_roots_le_roots hm.ne_zero hle
    have heq : B.charpoly = p :=
      eq_of_monic_of_dvd_of_natDegree_le hm B.charpoly_monic hdvd (by simp [p])
    exact ⟨-c,by simpa [p,sub_eq_add_neg] using heq⟩
  · rintro ⟨c,h⟩
    have hc0 : B.charpoly.coeff 0 ≠ 0 := by
      intro hc
      apply hB
      rw [Matrix.det_eq_sign_charpoly_coeff,hc,mul_zero]
    have hc : c ≠ 0 := by
      intro hzero
      apply hc0
      rw [h,hzero]
      simp [Nat.ne_of_lt hn]
    refine ⟨-c,neg_ne_zero.mpr hc,?_⟩
    intro z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,h]
    simp only [IsRoot.def,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
    exact eq_neg_iff_add_eq_zero.symm

/-- The sign tests alone characterize the matrices whose spectrum is always
    an n-th-root polygon. The forward implication also works without unitary assumptions. -/
theorem sign_polygon_iff_cycle [CharZero K] [IsAlgClosed K] [Nonempty V]
    (A : Matrix V V K) (hA : A.det ≠ 0) :
    (∀ d : V → K, (∀ i, d i = 1 ∨ d i = -1) →
      PolygonSpectrum (Matrix.diagonal d * A)) ↔ CycleSupport A := by
  have hdet (d : V → K) (hd : ∀ i, d i = 1 ∨ d i = -1) :
      (Matrix.diagonal d * A).det ≠ 0 := by
    rw [Matrix.det_mul,Matrix.det_diagonal]
    apply mul_ne_zero _ hA
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rcases hd i with h | h <;> simp [h]
  constructor
  · intro H
    apply (sign_binomial_iff_cycle A hA).mp
    intro d hd
    exact (polygon_iff_binomial _ (hdet d hd)).mp (H d hd)
  · intro H d hd
    exact (polygon_iff_binomial _ (hdet d hd)).mpr ⟨_, all_diagonal_binomial H d⟩

theorem all_nonzero_diagonal_polygon [CharZero K] [IsAlgClosed K] [Nonempty V]
    {A : Matrix V V K} (hA : A.det ≠ 0) (hs : CycleSupport A) (d : V → K) (hd : ∀ i,d i ≠ 0) :
    PolygonSpectrum (Matrix.diagonal d * A) := by
  have hdet : (Matrix.diagonal d * A).det ≠ 0 := by
    rw [Matrix.det_mul,Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)) hA
  exact (polygon_iff_binomial _ hdet).mpr ⟨_,all_diagonal_binomial hs d⟩

/-- The determinant specifies the constant coefficient under diagonal scaling. -/
theorem coeff_zero_diag [Nonempty V] (A : Matrix V V ℂ) (d : V → ℂ) :
    (Matrix.diagonal d * A).charpoly.coeff 0 =
      (∏ i,d i) * A.charpoly.coeff 0 := by
  apply mul_left_cancel₀ (show (-1:ℂ)^Fintype.card V ≠ 0 by simp)
  rw [← Matrix.det_eq_sign_charpoly_coeff,Matrix.det_mul,Matrix.det_diagonal,
    Matrix.det_eq_sign_charpoly_coeff A]
  ring

theorem norm_coeff_zero (A : Matrix V V ℂ) : ‖A.charpoly.coeff 0‖ = ‖A.det‖ := by
  rw [Matrix.det_eq_sign_charpoly_coeff]
  simp [norm_pow]

/-- Given determinant modulus one, the entire family of diagonal-unitary spectra
    equals the family of rotated n-th-root polygons iff the support is a single cycle.
    This includes every complex unitary matrix. -/
theorem unit_phase_family_iff [Nonempty V] (A : Matrix V V ℂ) (hA : ‖A.det‖ = 1) :
    ({s : Set ℂ | ∃ d : V → ℂ, (∀ i, ‖d i‖ = 1) ∧
      s = spectrum ℂ (Matrix.diagonal d * A)} =
      {s : Set ℂ | ∃ c : ℂ, ‖c‖ = 1 ∧ s = {z : ℂ | z ^ Fintype.card V = c}}) ↔
      CycleSupport A := by
  classical
  have hne : A.det ≠ 0 := by
    intro h
    rw [h,norm_zero] at hA
    norm_num at hA
  constructor
  · intro H
    apply (sign_polygon_iff_cycle A hne).mp
    intro d hd
    have hnorm : ∀ i, ‖d i‖ = 1 := by
      intro i
      rcases hd i with h | h <;> simp [h]
    have hmem : spectrum ℂ (Matrix.diagonal d * A) ∈
        {s : Set ℂ | ∃ d : V → ℂ, (∀ i, ‖d i‖ = 1) ∧
          s = spectrum ℂ (Matrix.diagonal d * A)} := ⟨d,hnorm,rfl⟩
    rw [H] at hmem
    obtain ⟨c,hc,heq⟩ := hmem
    refine ⟨c,?_ ,?_⟩
    · intro h
      rw [h,norm_zero] at hc
      norm_num at hc
    · intro z
      rw [heq]
      rfl
  · intro H
    ext s
    constructor
    · rintro ⟨d,hd,rfl⟩
      let B := Matrix.diagonal d * A
      let c := -B.charpoly.coeff 0
      have hb : ‖B.det‖ = 1 := by
        dsimp [B]
        rw [Matrix.det_mul,Matrix.det_diagonal,norm_mul,Complex.norm_prod]
        simp [hd,hA]
      have hc : ‖c‖ = 1 := by
        simp [c,norm_coeff_zero,hb]
      refine ⟨c,hc,?_⟩
      ext z
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly,all_diagonal_binomial H d]
      simp only [IsRoot.def,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
        Polynomial.eval_C,Set.mem_ofPred_eq,c]
      exact eq_neg_iff_add_eq_zero.symm
    · rintro ⟨c,hc,rfl⟩
      let v : V := Classical.choice ‹Nonempty V›
      let c0 := -A.charpoly.coeff 0
      have hc0 : ‖c0‖ = 1 := by simp [c0,norm_coeff_zero,hA]
      have hc0ne : c0 ≠ 0 := by
        intro h
        rw [h,norm_zero] at hc0
        norm_num at hc0
      let d : V → ℂ := fun i => if i=v then c/c0 else 1
      have hd : ∀ i, ‖d i‖ = 1 := by
        intro i
        by_cases he : i=v <;> simp [d,he,hc,hc0]
      have hprod : ∏ i,d i = c/c0 := by
        simp [d,Finset.prod_ite_eq']
      have hcoeff : -(Matrix.diagonal d * A).charpoly.coeff 0 = c := by
        rw [coeff_zero_diag,hprod,neg_mul_eq_mul_neg]
        change c/c0*c0=c
        exact div_mul_cancel₀ c hc0ne
      refine ⟨d,hd,?_⟩
      ext z
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly,all_diagonal_binomial H d]
      simp only [IsRoot.def,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
        Polynomial.eval_C,Set.mem_ofPred_eq]
      rw [← hcoeff]
      exact eq_neg_iff_add_eq_zero

theorem norm_det_of_unitary (A : Matrix V V ℂ) (h : Aᴴ * A = 1) : ‖A.det‖ = 1 := by
  have ht := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_one] at ht
  have hn := congrArg (fun z : ℂ => ‖z‖) ht
  simp at hn
  nlinarith [norm_nonneg A.det]

/-- Answer to the unitary question: exactly the weighted cyclic permutation matrices,
    up to simultaneous coordinate relabelling, give all rotated regular polygons. -/
theorem unitary_phase_family_iff [Nonempty V] (A : Matrix V V ℂ) (hA : Aᴴ * A = 1) :
    ({s : Set ℂ | ∃ d : V → ℂ, (∀ i, ‖d i‖ = 1) ∧
      s = spectrum ℂ (Matrix.diagonal d * A)} =
      {s : Set ℂ | ∃ c : ℂ, ‖c‖ = 1 ∧ s = {z : ℂ | z ^ Fintype.card V = c}}) ↔
      CycleSupport A :=
  unit_phase_family_iff A (norm_det_of_unitary A hA)

end PhaseSpectrum
