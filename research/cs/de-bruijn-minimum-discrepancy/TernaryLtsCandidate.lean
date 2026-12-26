import Mathlib
namespace OMA.S_de_bruijn_minimum_discrepancy
def occ {k : Nat} (w : Nat → Fin k) (a : Fin k) (s L : Nat) : Nat :=
  ((List.range L).filter fun i => w (s + i) = a).length
def IsDeBruijn (n k : Nat) (w : Nat → Fin k) : Prop :=
  (∀ i, w (i + k ^ n) = w i) ∧
    ∀ i j, i < k ^ n → j < k ^ n → (∀ t < n, w (i + t) = w (j + t)) → i = j
end OMA.S_de_bruijn_minimum_discrepancy
namespace OMA.R_de_bruijn_minimum_discrepancy_R1
def H3 : Prop := ∀ n : Nat, 3 ≤ n →
  ∃ w : Nat → Fin 3, OMA.S_de_bruijn_minimum_discrepancy.IsDeBruijn n 3 w ∧
    ∀ s L (a b : Fin 3), L ≤ 3 ^ n →
      OMA.S_de_bruijn_minimum_discrepancy.occ w a s L ≤
        OMA.S_de_bruijn_minimum_discrepancy.occ w b s L + n
end OMA.R_de_bruijn_minimum_discrepancy_R1

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

/-! Module N2Block -/


/-! General block-balance theorem: aligned permutation blocks imply
discrepancy at most two on every interval, of any length. -/
namespace N2Block

def occ {A : Type} [DecidableEq A] (w : Nat  →  A) (a : A) (s L : Nat) : Nat :=
  ((List.range L).filter fun i => w (s+i) = a).length

theorem occ_succ {A : Type} [DecidableEq A] (w : Nat  →  A) (a : A) (s L : Nat) :
    occ w a s (L+1) = occ w a s L + (if w (s+L) = a then 1 else 0) := by
  unfold occ
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : w (s+L) = a <;> simp [h]

theorem occ_zero {A : Type} [DecidableEq A] (w : Nat  →  A) (a : A) (s : Nat) :
    occ w a s 0 = 0 := rfl

theorem occ_add {A : Type} [DecidableEq A] (w : Nat  →  A) (a : A) (s l m : Nat) :
    occ w a s (l+m) = occ w a s l + occ w a (s+l) m := by
  induction m with
  | zero => simp [occ_zero]
  | succ m ih =>
    rw [Nat.add_succ, occ_succ, occ_succ, ih]
    rw [Nat.add_assoc s l m, Nat.add_assoc]

theorem occ_mono {A : Type} [DecidableEq A] (w : Nat  →  A) (a : A) (s l m : Nat)
    (h : l  ≤  m) : occ w a s l  ≤  occ w a s m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [occ_add]
  omega

theorem aligned_prefix {A : Type} [DecidableEq A] (w : Nat  →  A) (a : A) (k : Nat)
    (h : ∀ j, occ w a (j*k) k = 1) (j : Nat) :
    occ w a 0 (j*k) = j := by
  induction j with
  | zero => simp [occ_zero]
  | succ j ih =>
    rw [Nat.succ_mul, occ_add, ih, Nat.zero_add, h j]

theorem prefix_between {A : Type} [DecidableEq A] (w : Nat  →  A) (a : A) (k : Nat)
    (hk : 0  <  k)
    (h : ∀ j, occ w a (j*k) k = 1) (s : Nat) :
    s/k  ≤  occ w a 0 s ∧ occ w a 0 s  ≤  s/k + 1 := by
  have he : s = (s/k)*k + s % k := by
    have hdiv := Nat.div_add_mod s k
    rw [Nat.mul_comm] at hdiv
    omega
  have hr : s % k  <  k := Nat.mod_lt s hk
  have h1 : (s/k)*k  ≤  s := by omega
  have h2 : s  ≤  (s/k+1)*k := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h3 := occ_mono w a 0 ((s/k)*k) s h1
  have h4 := occ_mono w a 0 s ((s/k+1)*k) h2
  rw [aligned_prefix w a k h (s/k)] at h3
  rw [aligned_prefix w a k h (s/k+1)] at h4
  exact ⟨h3,h4⟩

theorem balanced_blocks {A : Type} [DecidableEq A] (w : Nat  →  A) (k : Nat)
    (hk : 0  <  k)
    (h : ∀ a j, occ w a (j*k) k = 1) :
    ∀ s L a b, occ w a s L  ≤  occ w b s L + 2 := by
  intro s L a b
  have a0 := prefix_between w a k hk (h a) s
  have a1 := prefix_between w a k hk (h a) (s+L)
  have b0 := prefix_between w b k hk (h b) s
  have b1 := prefix_between w b k hk (h b) (s+L)
  have ha := occ_add w a 0 s L
  have hb := occ_add w b 0 s L
  simp only [Nat.zero_add] at ha hb
  omega


-- Direct connection to order-two window injectivity for aligned rows.
def IsDeBruijn (n k : Nat) (w : Nat  →  Fin k) : Prop :=
  (∀ i, w (i + k ^ n) = w i) ∧
    ∀ i j, i  <  k ^ n  →  j  <  k ^ n  →  (∀ t  <  n, w (i + t) = w (j + t))  →  i = j

theorem row_window_injective (k : Nat) (w : Nat  →  Fin k)
    (hk : 0  <  k)
    (periodic : ∀ i, w (i+k^2) = w i)
    (insideNe : ∀ q r, q  <  k  →  r+1  <  k  → 
      w (q*k+r) ≠ w (q*k+r+1))
    (insideInj : ∀ q r q' r', q  <  k  →  q'  <  k  → 
      r+1  <  k  →  r'+1  <  k  → 
      w (q*k+r) = w (q'*k+r')  → 
      w (q*k+r+1) = w (q'*k+r'+1)  →  q=q' ∧ r=r')
    (endEq : ∀ q, q  <  k  → 
      w (q*k+(k-1)) = w (q*k+(k-1)+1))
    (endInj : ∀ q q', q  <  k  →  q'  <  k  → 
      w (q*k+(k-1)) = w (q'*k+(k-1))  →  q=q') :
    IsDeBruijn 2 k w := by
  refine ⟨periodic, ?_⟩
  intro i j hi hj H
  have hiq : i/k  <  k := by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    simpa [Nat.pow_succ] using hi
  have hjq : j/k  <  k := by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    simpa [Nat.pow_succ] using hj
  have hir := Nat.mod_lt i hk
  have hjr := Nat.mod_lt j hk
  have hii : i/k*k + i % k = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i k
  have hjj : j/k*k + j % k = j := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod j k
  have h0 := H 0 (by decide)
  have h1 := H 1 (by decide)
  simp only [Nat.add_zero] at h0
  have E0 : w (i/k*k+i % k) = w (j/k*k+j % k) := by simpa only [hii,hjj] using h0
  have E1 : w (i/k*k+i % k+1) = w (j/k*k+j % k+1) := by simpa only [hii,hjj] using h1
  by_cases hri : i % k+1  <  k
  · by_cases hrj : j % k+1  <  k
    · obtain ⟨a,b⟩ := insideInj (i/k) (i % k) (j/k) (j % k) hiq hjq hri hrj E0 E1
      rw [a,b] at hii
      omega
    · have HJ : j % k = k-1 := by omega
      have hn := insideNe (i/k) (i % k) hiq hri
      have he := endEq (j/k) hjq
      rw [HJ] at E0 E1
      exact False.elim (hn (E0.trans (he.trans E1.symm)))
  · have HI : i % k = k-1 := by omega
    by_cases hrj : j % k+1  <  k
    · have hn := insideNe (j/k) (j % k) hjq hrj
      have he := endEq (i/k) hiq
      rw [HI] at E0 E1
      exact False.elim (hn (E0.symm.trans (he.trans E1)))
    · have HJ : j % k = k-1 := by omega
      rw [HI,HJ] at E0
      have he := endInj (i/k) (j/k) hiq hjq E0
      rw [he,HI] at hii
      rw [HJ] at hjj
      omega

theorem order_two_from_aligned_rows (k : Nat) (w : Nat  →  Fin k)
    (hk : 0  <  k)
    (periodic : ∀ i, w (i+k^2) = w i)
    (insideNe : ∀ q r, q  <  k  →  r+1  <  k  → 
      w (q*k+r) ≠ w (q*k+r+1))
    (insideInj : ∀ q r q' r', q  <  k  →  q'  <  k  → 
      r+1  <  k  →  r'+1  <  k  → 
      w (q*k+r) = w (q'*k+r')  → 
      w (q*k+r+1) = w (q'*k+r'+1)  →  q=q' ∧ r=r')
    (endEq : ∀ q, q  <  k  → 
      w (q*k+(k-1)) = w (q*k+(k-1)+1))
    (endInj : ∀ q q', q  <  k  →  q'  <  k  → 
      w (q*k+(k-1)) = w (q'*k+(k-1))  →  q=q')
    (block : ∀ a j, occ w a (j*k) k = 1) :
    IsDeBruijn 2 k w ∧ ∀ s L (a b : Fin k), L  ≤  k^2  → 
      occ w a s L  ≤  occ w b s L + 2 := by
  refine ⟨row_window_injective k w hk periodic insideNe insideInj endEq endInj, ?_⟩
  intro s L a b _
  exact balanced_blocks w k hk block s L a b


def wordOfRows {k : Nat} (R : Nat  →  Nat  →  Fin k) (i : Nat) : Fin k :=
  R ((i/k) % k) (i % k)

theorem wordOfRows_eval {k : Nat} (hk : 0  <  k) (R : Nat  →  Nat  →  Fin k)
    (q r : Nat) (hr : r  <  k) :
    wordOfRows R (q*k+r) = R (q % k) r := by
  unfold wordOfRows
  rw [Nat.mul_comm q k, Nat.mul_add_div hk, Nat.mul_add_mod, Nat.div_eq_of_lt hr,
    Nat.mod_eq_of_lt hr, Nat.add_zero]

theorem wordOfRows_periodic {k : Nat} (hk : 0  <  k) (R : Nat  →  Nat  →  Fin k) (i : Nat) :
    wordOfRows R (i+k^2) = wordOfRows R i := by
  unfold wordOfRows
  rw [show k^2 = k*k by simp [Nat.pow_succ], Nat.add_mul_div_right i k hk,
    Nat.add_mul_mod_self_right, Nat.add_mod_right]

theorem singleton_filter_of_unique {A : Type} [DecidableEq A]
    (l : List A) (r : A) (nd : l.Nodup) (hr : r ∈ l)
    (hu : ∀ x, x ∈ l  →  x = r) : l.length = 1 := by
  cases l with
  | nil => simp at hr
  | cons a l =>
    have ha := hu a (by simp)
    subst a
    cases l with
    | nil => rfl
    | cons b l =>
      have hb := hu b (by simp)
      subst b
      simp at nd

theorem block_of_rows {k : Nat} (hk : 0  <  k) (R : Nat  →  Nat  →  Fin k)
    (hrow : ∀ q, q  <  k  →  ∀ a : Fin k, ∃ r, r  <  k ∧ R q r = a ∧
      ∀ s, s  <  k  →  R q s = a  →  s = r) :
    ∀ a j, occ (wordOfRows R) a (j*k) k = 1 := by
  intro a j
  obtain ⟨r,hr,he,hu⟩ := hrow (j % k) (Nat.mod_lt j hk) a
  unfold occ
  let l := (List.range k).filter fun i => wordOfRows R (j*k+i) = a
  change l.length = 1
  have nd : l.Nodup := List.Sublist.nodup List.filter_sublist List.nodup_range
  have hm : r ∈ l := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hr, by simp [wordOfRows_eval hk R j r hr, he]⟩
  apply singleton_filter_of_unique l r nd hm
  intro x hx
  obtain ⟨hx,hx'⟩ := List.mem_filter.mp hx
  have hxk := List.mem_range.mp hx
  have hEq : wordOfRows R (j*k+x) = a := by simpa using hx'
  rw [wordOfRows_eval hk R j x hxk] at hEq
  exact hu x hxk hEq

theorem order_two_from_cyclic_rows (k : Nat) (hk : 0  <  k) (R : Nat  →  Nat  →  Fin k)
    (hrow : ∀ q, q  <  k  →  ∀ a : Fin k, ∃ r, r  <  k ∧ R q r = a ∧
      ∀ s, s  <  k  →  R q s = a  →  s = r)
    (hne : ∀ q r, q  <  k  →  r+1  <  k  →  R q r ≠ R q (r+1))
    (hinj : ∀ q r q' r', q  <  k  →  q'  <  k  →  r+1  <  k  →  r'+1  <  k  → 
      R q r = R q' r'  →  R q (r+1) = R q' (r'+1)  →  q=q' ∧ r=r')
    (hjoin : ∀ q, q  <  k  →  R q (k-1) = R ((q+1) % k) 0)
    (hend : ∀ q q', q  <  k  →  q'  <  k  →  R q (k-1) = R q' (k-1)  →  q=q') :
    ∃ w : Nat  →  Fin k, IsDeBruijn 2 k w ∧ ∀ s L (a b : Fin k), L  ≤  k^2  → 
      occ w a s L  ≤  occ w b s L + 2 := by
  refine ⟨wordOfRows R, order_two_from_aligned_rows k (wordOfRows R) hk
    (wordOfRows_periodic hk R) ?_ ?_ ?_ ?_ (block_of_rows hk R hrow)⟩
  · intro q r hq hr
    have hr0 : r  <  k := by omega
    rw [wordOfRows_eval hk R q r hr0, Nat.mod_eq_of_lt hq,
      Nat.add_assoc, wordOfRows_eval hk R q (r+1) hr, Nat.mod_eq_of_lt hq]
    exact hne q r hq hr
  · intro q r q' r' hq hq' hr hr' h0 h1
    have hr0 : r  <  k := by omega
    have hr0' : r'  <  k := by omega
    rw [wordOfRows_eval hk R q r hr0, wordOfRows_eval hk R q' r' hr0',
      Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at h0
    rw [Nat.add_assoc, Nat.add_assoc, wordOfRows_eval hk R q (r+1) hr,
      wordOfRows_eval hk R q' (r'+1) hr', Nat.mod_eq_of_lt hq,
      Nat.mod_eq_of_lt hq'] at h1
    exact hinj q r q' r' hq hq' hr hr' h0 h1
  · intro q hq
    have hr : k-1  <  k := by omega
    rw [wordOfRows_eval hk R q (k-1) hr, Nat.mod_eq_of_lt hq]
    have H : q*k+(k-1)+1 = (q+1)*k+0 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_zero]; omega
    rw [H, wordOfRows_eval hk R (q+1) 0 hk]
    exact hjoin q hq
  · intro q q' hq hq' H
    have hr : k-1  <  k := by omega
    rw [wordOfRows_eval hk R q (k-1) hr, wordOfRows_eval hk R q' (k-1) hr,
      Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at H
    exact hend q q' hq hq' H

end N2Block


/-! Module SmallWords -/

namespace SmallWords
open N2Block

def w2 (i:Nat):Fin 2 := if i % 4 < 2 then 0 else 1
def arr5 : List (Fin 5) := [0,4,4,2,3,1,1,0,2,4,3,3,2,0,1,4,0,3,4,1,2,2,1,3,0]
def w5 (i:Nat):Fin 5 := arr5.getD (i % 25) 0

theorem occ_start_mod {k p:Nat} (w:Nat → Fin k) (h:∀ i j, i % p=j % p → w i=w j)
    (a:Fin k) (s L:Nat) : occ w a s L=occ w a (s % p) L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [occ_succ,occ_succ,ih]
    have H : w (s+L)=w (s % p+L) := h _ _ (Nat.mod_add_mod s p L).symm
    rw [H]

theorem finite_cert {k:Nat} (hk:0 < k) (w:Nat → Fin k)
    (hmod:∀ i j, i % (k^2)=j % (k^2) → w i=w j)
    (hinj:∀ i j:Fin (k^2), w i.val=w j.val  →  w (i.val+1)=w (j.val+1)  →  i=j)
    (hocc:∀ s:Fin (k^2),∀ L:Fin (k^2+1),∀ a b:Fin k,
      occ w a s.val L.val ≤ occ w b s.val L.val+2) :
    IsDeBruijn 2 k w ∧ ∀ s L (a b:Fin k), L ≤ k^2 → occ w a s L ≤ occ w b s L+2 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    exact hmod _ _ (Nat.add_mod_right i (k^2))
  · intro i j hi hj H
    exact congrArg Fin.val (hinj ⟨i,hi⟩ ⟨j,hj⟩ (H 0 (by decide)) (H 1 (by decide)))
  · intro s L a b hL
    rw [occ_start_mod w hmod a s L,occ_start_mod w hmod b s L]
    have hp : 0 < k^2 := Nat.pow_pos hk
    exact hocc ⟨s % (k^2),Nat.mod_lt _ hp⟩ ⟨L,by omega⟩ a b

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem two : IsDeBruijn 2 2 w2 ∧ ∀ s L (a b:Fin 2), L ≤ 2^2 → occ w2 a s L ≤ occ w2 b s L+2 := by
  apply finite_cert (by decide)
  · intro i j h
    unfold w2
    change i % 4=j % 4 at h
    rw [h]
  · decide
  · decide

theorem five : IsDeBruijn 2 5 w5 ∧ ∀ s L (a b:Fin 5), L ≤ 5^2 → occ w5 a s L ≤ occ w5 b s L+2 := by
  apply finite_cert (by decide)
  · intro i j h
    unfold w5
    change i % 25=j % 25 at h
    rw [h]
  · decide
  · decide

end SmallWords


/-! Module BinaryJoin -/


namespace BinaryJoin
open Equiv Equiv.Perm
variable {A:Type} [Fintype A] [DecidableEq A]

def ReachOn (p:Perm A) (S:Finset A) : Prop :=
  ∀ P:A → Prop, (∀ x∈S, P x  →  P (p x))  →  ∀ x∈S, ∀ y∈S, P x  →  P y

theorem cycle_reach {p:Perm A} {S:Finset A} (h:p.IsCycleOn (↑S:Set A)) : ReachOn p S := by
  intro P st x hx y hy hp
  obtain ⟨n,hn,H⟩:=h.exists_pow_eq hx hy
  rw [←H]
  have Hmem : ∀ n:Nat, (p^n) x∈S := by
    intro n
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',mul_apply]
      exact h.1.mapsTo ih
  clear H hn
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_apply]
    exact st _ (Hmem n) ih

theorem reach_cycle {p:Perm A} {S:Finset A}
    (h:p.IsCycleOn (↑S:Set A) ∨ Set.BijOn p (↑S:Set A) (↑S:Set A)) (hr:ReachOn p S) :
    p.IsCycleOn (↑S:Set A) := by
  rcases h with h|h
  · exact h
  · refine ⟨h,?_⟩
    intro x hx y hy
    exact hr (p.SameCycle x) (fun _ _ H=>H.apply_right) x hx y hy SameCycle.rfl

-- Joining two disjoint cycles with a transposition at one vertex in each.
theorem join {p:Perm A} {S T:Finset A} (hS:p.IsCycleOn (↑S:Set A))
    (hT:p.IsCycleOn (↑T:Set A)) (dis:Disjoint S T) {a b:A} (ha:a∈S) (hb:b∈T) :
    (p*swap a b).IsCycleOn (↑(S∪T):Set A) := by
  have aT:a∉T := fun h=>Finset.disjoint_left.mp dis ha h
  have bS:b∉S := fun h=>Finset.disjoint_left.mp dis h hb
  have ab:a≠b := fun h=>bS (h ▸ ha)
  have pU : Set.BijOn p (↑(S∪T):Set A) (↑(S∪T):Set A) := by
    simpa using hS.1.union hT.1
  have sU : Set.BijOn (swap a b) (↑(S∪T):Set A) (↑(S∪T):Set A) :=
    bijOn_swap (by simp [ha]) (by simp [hb])
  apply reach_cycle (Or.inr (by simpa [mul_apply] using pU.comp sU))
  intro P step x hx y hy px
  simp only [mul_apply] at step
  have hEq : P a ↔ P b := by
    constructor
    · intro H
      have Hpb : P (p b) := by simpa using step a (by simp [ha]) H
      apply cycle_reach hT (fun z=>P z) (fun z hz hpz=>?_ ) (p b) (hT.1.mapsTo hb) b hb Hpb
      -- To reach b, allow a stopped predicate; assuming b is not in P, there is no exceptional point.
      by_cases e:z=b
      · subst z
        exact Hpb
      · have nzA:z≠a := fun he=>aT (he ▸ hz)
        have H:=step z (by simp [hz]) hpz
        rwa [swap_apply_of_ne_of_ne nzA e] at H
    · intro H
      have Hpa : P (p a) := by simpa using step b (by simp [hb]) H
      apply cycle_reach hS P (fun z hz hpz=>?_ ) (p a) (hS.1.mapsTo ha) a ha Hpa
      by_cases e:z=a
      · subst z; exact Hpa
      · have H := step z (by simp [hz]) hpz
        have nzB:z≠b := fun he=>bS (he ▸ hz)
        rwa [swap_apply_of_ne_of_ne e nzB] at H
  have stepS : ∀ z∈S, P z  →  P (p z) := by
    intro z hz hpz
    by_cases e:z=a
    · subst z
      simpa using step b (by simp [hb]) (hEq.mp hpz)
    · have nzB:z≠b := fun he=>bS (he ▸ hz)
      have H:=step z (by simp [hz]) hpz
      rwa [swap_apply_of_ne_of_ne e nzB] at H
  have stepT : ∀ z∈T, P z  →  P (p z) := by
    intro z hz hpz
    by_cases e:z=b
    · subst z
      simpa using step a (by simp [ha]) (hEq.mpr hpz)
    · have nzA:z≠a := fun he=>aT (he ▸ hz)
      have H:=step z (by simp [hz]) hpz
      rwa [swap_apply_of_ne_of_ne nzA e] at H
  have Pa : P a := by
    rcases Finset.mem_union.mp hx with hx|hx
    · exact cycle_reach hS P stepS x hx a ha px
    · exact hEq.mpr (cycle_reach hT P stepT x hx b hb px)
  rcases Finset.mem_union.mp hy with hy|hy
  · exact cycle_reach hS P stepS a ha y hy Pa
  · exact cycle_reach hT P stepT b hb y hy (hEq.mp Pa)

end BinaryJoin

/-! Module BinaryGreedy -/


namespace BinaryGreedy
open Equiv Equiv.Perm BinaryJoin
variable {A:Type} [Fintype A] [DecidableEq A]

noncomputable def orbit (F:Perm A) (a:A) : Finset A := by
  classical
  exact Finset.univ.filter (fun x=>F.SameCycle a x)

theorem mem_orbit (F:Perm A) (a x:A) : x∈orbit F a ↔ F.SameCycle a x := by
  classical
  simp [orbit]

theorem orbit_mem (F:Perm A) (a:A) : a∈orbit F a := (mem_orbit F a a).2 SameCycle.rfl

theorem orbit_cycle (F:Perm A) (a:A) : F.IsCycleOn (↑(orbit F a):Set A) := by
  refine ⟨F.bijOn (fun x=>?_ ),?_⟩
  · change F x∈orbit F a ↔ x∈orbit F a
    simp [mem_orbit,sameCycle_apply_right]
  · intro x hx y hy
    exact ((mem_orbit F a x).1 hx).symm.trans ((mem_orbit F a y).1 hy)

theorem orbit_disjoint {F:Perm A} {S:Finset A} (hs:∀ x,F x∈S ↔ x∈S)
    {a:A} (ha:a∉S) : Disjoint S (orbit F a) := by
  apply Finset.disjoint_left.mpr
  intro x hx hO
  have H:=cycle_reach (orbit_cycle F a) (fun z=>z∈S)
    (fun z _ hz=>(hs z).2 hz) x hO a (orbit_mem F a) hx
  exact ha H

theorem agrees_cycle {p F:Perm A} {S:Finset A}
    (h:F.IsCycleOn (↑S:Set A)) (he:∀ x∈S,p x=F x) : p.IsCycleOn (↑S:Set A) := by
  have H : Set.BijOn p (↑S:Set A) (↑S:Set A) := h.1.congr (fun x hx=> (he x hx).symm)
  apply reach_cycle (Or.inr H)
  intro P st x hx y hy px
  exact cycle_reach h P (fun z hz hzP=>by rw [←he z hz]; exact st z hz hzP) x hx y hy px

structure Data (A:Type) [Fintype A] [DecidableEq A] where
  F : Perm A
  T : Perm A
  C : A → A
  root : A
  h : A → Bool
  w : A → Int
  n : Nat
  Tinvolution : ∀ a,T (T a)=a
  Tne : ∀ a,T a≠a
  Ccycle : ∀ a,F.SameCycle a (C a)
  Ccomm : ∀ a,T (C a)=C (T a)
  Cbit : ∀ a,h (C a)=!(h a)
  Tbit : ∀ a,h (T a)=!(h a)
  inc : ∀ a, w (F a)=w a+(if h a then -1 else 1)
  flat : ∀ a, w (F (T a))=w a
  weight_bound : ∀ a,0 ≤ w a ∧ w a ≤ n
  top_root : ∀ a,w a=n  →  F.SameCycle root a
  connected : ∀ S:Finset A, root∈S  →  (∀ a,F a∈S ↔ a∈S)  → 
    (∀ a∈S,T a∈S)  →  S=Finset.univ

def pot (D:Data A) (d:A → Bool) (a:A) : Int := D.w a + if d a then 1 else 0

structure Inv (D:Data A) (S:Finset A) (p:Perm A) (d:A → Bool) : Prop where
  root : D.root∈S
  stable : ∀ a,D.F a∈S ↔ a∈S
  cycle : p.IsCycleOn (↑S:Set A)
  untouched : ∀ a, a∉S ∨ D.T a∉S  →  p a=D.F a
  depths : ∀ a,d (D.F a)=d a
  root_zero : d D.root=false
  arc : ∀ a,p a=D.F a ∨ p a=D.F (D.T a)
  increment : ∀ a,pot D d (p a)=pot D d a+(if D.h a then -1 else 1)

theorem depth_same {D:Data A} {S:Finset A} {p:Perm A} {d:A → Bool}
    (I:Inv D S p d) {a b:A} (h:D.F.SameCycle a b) : d a=d b := by
  have hO:b∈orbit D.F a := (mem_orbit D.F a b).2 h
  exact (cycle_reach (orbit_cycle D.F a) (fun x=>d a=d x) 
    (fun x _ hx=>by rw [I.depths]; exact hx) a (orbit_mem _ _) b hO rfl)

theorem init (D:Data A) : Inv D (orbit D.F D.root) D.F (fun _=>false) where
  root:=orbit_mem _ _
  stable:=fun a=>by simp [mem_orbit,sameCycle_apply_right]
  cycle:=orbit_cycle _ _
  untouched:=fun _ _=>rfl
  depths:=fun _=>rfl
  root_zero:=rfl
  arc:=fun _=>Or.inl rfl
  increment:=fun a=>by simpa [pot] using D.inc a

theorem oriented_boundary {D:Data A} {S:Finset A} {p:Perm A} {d:A → Bool}
    (I:Inv D S p d) (hS:S≠Finset.univ) :
    ∃ a, a∈S ∧ D.T a∉S ∧ D.h a=d a := by
  have H:¬∀ a∈S,D.T a∈S := fun h=>hS (D.connected S I.root I.stable h)
  push_neg at H
  obtain ⟨a,ha,hT⟩:=H
  by_cases he:D.h a=d a
  · exact ⟨a,ha,hT,he⟩
  · have hS' : D.C a∈S :=
      cycle_reach (orbit_cycle D.F a) (fun x=>x∈S) (fun x _ hx=>(I.stable x).2 hx)
        a (orbit_mem _ _) (D.C a) ((mem_orbit _ _ _).2 (D.Ccycle a)) ha
    have hT' : D.T (D.C a)∉S := by
      rw [D.Ccomm]
      intro hc
      apply hT
      exact cycle_reach (orbit_cycle D.F (D.T a)) (fun x=>x∈S)
        (fun x _ hx=>(I.stable x).2 hx) (D.C (D.T a)) ((mem_orbit _ _ _).2 (D.Ccycle _))
        (D.T a) (orbit_mem _ _) hc
    refine ⟨D.C a,hS',hT',?_⟩
    rw [←depth_same I (D.Ccycle a),D.Cbit]
    cases h:D.h a <;> cases k:d a <;> simp_all

theorem extend {D:Data A} {S:Finset A} {p:Perm A} {d:A → Bool}
    (I:Inv D S p d) (hS:S≠Finset.univ) :
    ∃ (U:Finset A) (q:Perm A) (e:A → Bool), S ⊂ U ∧ Inv D U q e := by
  classical
  obtain ⟨a,ha,hb,hbit⟩:=oriented_boundary I hS
  let b:=D.T a
  let T:=orbit D.F b
  let U:=S∪T
  let q:=p*swap a b
  let e:A → Bool:=fun x=>if x∈T then !(d a) else d x
  have hbT : b∈T:=orbit_mem _ _
  have dis : Disjoint S T:=orbit_disjoint I.stable hb
  have aT : a∉T:=fun h=>Finset.disjoint_left.mp dis ha h
  have rootT : D.root∉T:=fun h=>Finset.disjoint_left.mp dis I.root h
  have ab : a≠b:=(D.Tne a).symm
  have stableT : ∀ x,D.F x∈T ↔ x∈T:=fun x=>by simp [T,mem_orbit,sameCycle_apply_right]
  have pT : ∀ x∈T,p x=D.F x := fun x hx=>I.untouched x (Or.inl (fun h=>Finset.disjoint_left.mp dis h hx))
  have pA : p a=D.F a := I.untouched a (Or.inr hb)
  have pB : p b=D.F b := pT b hbT
  have qA : q a=D.F b := by simp [q,mul_apply,pB]
  have qB : q b=D.F a := by simp [q,mul_apply,pA]
  have qOther : ∀ x,x≠a  →  x≠b  →  q x=p x := by
    intro x h1 h2; simp [q,mul_apply,swap_apply_of_ne_of_ne h1 h2]
  have eT : ∀ x∈T,e x=!(d a) := fun x h=>if_pos h
  have eN : ∀ x∉T,e x=d x := fun x h=>if_neg h
  refine ⟨U,q,e,?_,?_⟩
  · change S ⊂ S∪T
    apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨Finset.subset_union_left,fun h=>hb (h ▸ Finset.mem_union_right S hbT)⟩
  refine ⟨by simp [U,I.root],?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    simp only [U,Finset.mem_union]
    rw [I.stable,stableT]
  · exact BinaryJoin.join I.cycle (agrees_cycle (orbit_cycle D.F b) pT) dis ha hbT
  · intro x hx
    have hxa : x≠a := by
      intro h
      subst x
      rcases hx with hx|hx
      · exact hx (Finset.mem_union_left T ha)
      · exact hx (Finset.mem_union_right S hbT)
    have hxb : x≠b := by
      intro h
      subst x
      rcases hx with hx|hx
      · exact hx (Finset.mem_union_right S hbT)
      · exact hx (by rw [show D.T b=a from D.Tinvolution a]; exact Finset.mem_union_left T ha)
    rw [qOther x hxa hxb]
    exact I.untouched x (hx.imp (fun h ha=>h (Finset.mem_union_left T ha))
      (fun h ha=>h (Finset.mem_union_left T ha)))
  · intro x
    by_cases h:x∈T
    · rw [eT _ ((stableT x).2 h),eT _ h]
    · rw [eN _ (fun h' => h ((stableT x).1 h')),eN _ h,I.depths]
  · rw [eN _ rootT,I.root_zero]
  · intro x
    by_cases hxa:x=a
    · subst x
      exact Or.inr qA
    · by_cases hxb:x=b
      · subst x
        exact Or.inr (by rw [show D.T b=a from D.Tinvolution a]; exact qB)
      · rw [qOther x hxa hxb]
        exact I.arc x
  · intro x
    by_cases hxa:x=a
    · subst x
      rw [qA,pot,pot,eT _ ((stableT b).2 hbT),eN _ aT,D.flat, hbit]
      cases h:d a <;> simp
    · by_cases hxb:x=b
      · subst x
        have hfa : D.F a∉T := fun h=>aT ((stableT a).1 h)
        have hflat : D.w (D.F a)=D.w b := by
          have H:=D.flat b
          rw [show D.T b=a from D.Tinvolution a] at H
          exact H
        rw [qB,pot,pot,eN _ hfa,eT _ hbT,I.depths,hflat,show D.h b=!(D.h a) from D.Tbit a,hbit]
        cases h:d a <;> simp
      · rw [qOther x hxa hxb]
        by_cases hx:x∈T
        · rw [pT x hx,pot,pot,eT _ ((stableT x).2 hx),eT _ hx,D.inc]
          omega
        · have hpx:p x∉T := by
            intro h
            by_cases hs:x∈S
            · exact Finset.disjoint_left.mp dis (I.cycle.1.mapsTo hs) h
            · rw [I.untouched x (Or.inl hs)] at h
              exact hx ((stableT x).1 h)
          rw [pot,pot,eN _ hpx,eN _ hx]
          exact I.increment x

theorem all (D:Data A) : ∃ p d, Inv D Finset.univ p d := by
  classical
  let C : Finset (Finset A) := Finset.univ.filter (fun S=>∃ p d, Inv D S p d)
  have hC:C.Nonempty:=⟨orbit D.F D.root,by simp [C]; exact ⟨D.F,fun _=>false,init D⟩⟩
  obtain ⟨S,hSC,hmax⟩:=Finset.exists_max_image C Finset.card hC
  have H : ∃ p d, Inv D S p d := by simpa [C] using hSC
  obtain ⟨p,d,I⟩:=H
  by_cases he:S=Finset.univ
  · exact ⟨p,d,he ▸ I⟩
  · obtain ⟨U,q,e,hsub,IU⟩:=extend I he
    have hUC:U∈C:=by simp [C]; exact ⟨q,e,IU⟩
    exact False.elim (not_lt_of_ge (hmax U hUC) (Finset.card_lt_card hsub))

theorem potential_bound {D:Data A} {p:Perm A} {d:A → Bool} (I:Inv D Finset.univ p d) :
    ∀ a, 0 ≤ pot D d a ∧ pot D d a ≤ D.n := by
  intro a
  obtain ⟨lo,hi⟩:=D.weight_bound a
  by_cases h:D.w a=D.n
  · have Hd := depth_same I (D.top_root a h)
    rw [I.root_zero] at Hd
    simp [pot,Hd.symm,lo,hi]
  · cases hd:d a <;> simp [pot,hd] <;> omega

end BinaryGreedy

/-! Module TernaryRegister -/


namespace TernaryRegister
open Equiv Equiv.Perm BinaryJoin
abbrev State (n:Nat) := Fin (n+1) → Fin 3

def head {n:Nat} (s:State n) := s 0

def append {n:Nat} (s:State n) (b:Fin 3) : State n :=
  Fin.snoc (fun i:Fin n=>s i.succ) b

def F (n:Nat) : Perm (State n) where
  toFun s:=append s (head s+1)
  invFun s:=Fin.cons (s (Fin.last n)-1) (fun i:Fin n=>s i.castSucc)
  left_inv s:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i <;> simp [append,head]
  right_inv s:=by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,head]

def changeHead {n:Nat} (s:State n) (d:Fin 3) : State n :=
  Fin.cons (s 0+d) (fun i:Fin n=>s i.succ)

def translateT {n:Nat} (s:State n) (d:Fin 3) : State n := fun i=>s i+d

@[simp] theorem F_apply {n:Nat} (s:State n) : F n s=append s (head s+1) := rfl

theorem append_index {n:Nat} (s:State n) (b:Fin 3) (i:Fin (n+1)) :
    append s b i=if h:i.val < n then s ⟨i.val+1,by omega⟩ else b := by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [append]
  · simp [append,j.isLt]
    rfl

theorem pow_index {n:Nat} (s:State n) (t:Nat) (ht:t ≤ n+1) (i:Fin (n+1)) :
    (F n ^ t) s i =
      if h:i.val+t < n+1 then s ⟨i.val+t,h⟩ else s ⟨i.val+t-(n+1),by have hi:=i.isLt;omega⟩+1 := by
  induction t generalizing i with
  | zero => simp [i.isLt]
  | succ t ih =>
    rw [pow_succ',mul_apply,F_apply,append_index]
    split
    · rename_i h
      rw [ih (by omega)]
      simp only [Fin.val_mk]
      by_cases H:i.val+(t+1) < n+1
      · rw [dif_pos (by omega : i.val+1+t < n+1),dif_pos H]
        congr 1; apply Fin.ext; simp; omega
      · rw [dif_neg (by omega : ¬i.val+1+t < n+1),dif_neg H]
        congr 2; apply Fin.ext; simp; omega
    · rename_i h
      have hi:i.val=n:=by have H:=i.isLt; omega
      simp only [head]
      rw [ih (by omega)]
      simp [show t < n+1 by omega,show ¬i.val+(t+1) < n+1 by omega]
      congr 2; omega

theorem pow_translate {n:Nat} (s:State n) : (F n^(n+1)) s=translateT s 1 := by
  funext i
  rw [pow_index s (n+1) (by omega)]
  simp [translateT,show ¬i.val+(n+1) < n+1 by omega]

theorem translate_cycle {n:Nat} (s:State n) (d:Fin 3) : (F n).SameCycle s (translateT s d) := by
  fin_cases d
  · change (F n).SameCycle s (translateT s 0)
    have H:translateT s 0=s:=by funext i; simp [translateT]
    rw [H]
  · change (F n).SameCycle s (translateT s 1)
    rw [←pow_translate]; exact SameCycle.rfl.pow_right
  · change (F n).SameCycle s (translateT s 2)
    have H : translateT s 2=translateT (translateT s 1) 1 := by
      funext i; simp [translateT,add_assoc]
    rw [H,←pow_translate,←pow_translate]
    exact SameCycle.rfl.pow_right.pow_right

theorem translate_comm {n:Nat} (s:State n) (a b:Fin 3) :
    changeHead (translateT s a) b=translateT (changeHead s b) a := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [changeHead,translateT,add_assoc,add_comm,add_left_comm]
  · simp [changeHead,translateT]

theorem head_change {n:Nat} (s:State n) (d:Fin 3) :
    head (changeHead s d)=head s+d := by simp [head,changeHead]

theorem change_twice {n:Nat} (s:State n) (d e:Fin 3) :
    changeHead (changeHead s d) e=changeHead s (d+e) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [changeHead,add_assoc]

theorem change_zero {n:Nat} (s:State n) : changeHead s 0=s := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [changeHead]

theorem append_choice {n:Nat} (s:State n) (b:Fin 3) :
    append s b=F n (changeHead s (b-(head s+1))) := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [append,head,changeHead]; abel
  · simp [append,head,changeHead]

def root (n:Nat) : State n:=fun _=>0

def window {n:Nat} (s:State n) (t:Nat) (ht:t ≤ n+1) : State n :=
  fun i=>if h:i.val+t < n+1 then 0 else s ⟨i.val+t-(n+1),by have hi:=i.isLt;omega⟩

theorem window_zero {n:Nat} (s:State n) : window s 0 (by omega)=root n := by
  funext i; simp [window,root,i.isLt]

theorem window_full {n:Nat} (s:State n) : window s (n+1) (by omega)=s := by
  funext i
  unfold window
  rw [dif_neg (by omega)]
  congr 1; apply Fin.ext; simp

theorem window_step {n:Nat} (s:State n) (t:Nat) (ht:t < n+1) :
    append (window s t (by omega)) (s ⟨t,ht⟩) = window s (t+1) (by omega) := by
  funext i
  rw [append_index]
  split
  · rename_i h
    unfold window
    by_cases H:i.val+(t+1) < n+1
    · rw [dif_pos (by change i.val+1+t < n+1;omega),dif_pos H]
    · rw [dif_neg (by change ¬i.val+1+t < n+1;omega),dif_neg H]
      congr 1; apply Fin.ext; simp; omega
  · rename_i h
    have hi:i.val=n:=by have H:=i.isLt;omega
    simp only [window]
    rw [dif_neg (by omega)]
    congr 1; apply Fin.ext; simp; omega

theorem connected (n:Nat) (S:Finset (State n)) (hr:root n∈S)
    (hF:∀ a,F n a∈S ↔ a∈S) (hT:∀ a∈S,∀ d,changeHead a d∈S) : S=Finset.univ := by
  classical
  ext s
  simp only [Finset.mem_univ,iff_true]
  have H : ∀ t:Nat,∀ ht:t ≤ n+1,window s t ht∈S := by
    intro t
    induction t with
    | zero => intro ht; rw [window_zero]; exact hr
    | succ t ih =>
      intro ht
      rw [←window_step s t (by omega),append_choice]
      exact (hF _).2 (hT _ (ih (by omega)) _)
  have H':=H (n+1) (by omega)
  rwa [window_full] at H'

end TernaryRegister

/-! Module TernaryGreedy -/


namespace TernaryGreedy
open Equiv Equiv.Perm BinaryJoin BinaryGreedy TernaryRegister

noncomputable def partner {n:Nat} (d:State n → Fin 3) (x:State n) : State n :=
  changeHead x (d x-(head x+1))

def Valid {n:Nat} (p:Perm (State n)) (d:State n → Fin 3) (x:State n) : Prop :=
  (p x=F n x ∧ d (p x)=d x) ∨
  (p x=F n (partner d x) ∧ d (p x)=head x+1)

theorem partner_head {n:Nat} (d:State n → Fin 3) (x:State n) :
    head (partner d x)+1=d x := by
  unfold partner
  rw [head_change]
  abel

theorem partner_reverse {n:Nat} (d:State n → Fin 3) (a b:State n) (hb:b=partner d a)
    (e:State n → Fin 3) (he:e b=head a+1) : partner e b=a := by
  unfold partner
  rw [he]
  have H:=partner_head d a
  rw [hb,H]
  unfold partner
  rw [change_twice]
  have E : (d a-(head a+1) + (head a+1-d a))=0 := by abel
  rw [E,change_zero]

structure CoreSpec (n:Nat) where
  core : Finset (State n)
  p : Perm (State n)
  d : State n → Fin 3
  root_mem : root n∈core
  stable : ∀ x,F n x∈core ↔ x∈core
  cycle : p.IsCycleOn (↑core:Set (State n))
  outside : ∀ x∉core,p x=F n x
  valid : ∀ x∈core,Valid p d x
  pure_mem : ∀ a,(fun _=>a)∈core
  pure_ne : ∀ a,d (fun _=>a)≠a
  -- A boundary covering lemma proved from the 15-switch template.
  boundary : ∀ S:Finset (State n), core⊆S  →  (∀ x,F n x∈S ↔ x∈S)  → 
    (∀ x∈core,p x=F n x  →  partner d x∈S)  → 
    (∀ x∈S,x∉core  →  ∀ b:Fin 3,changeHead x b∈S)  → 
    ∀ x∈core,∀ b:Fin 3,changeHead x b∈S

structure Inv {n:Nat} (D:CoreSpec n) (S:Finset (State n)) (p:Perm (State n))
    (d:State n → Fin 3) : Prop where
  contains : D.core⊆S
  stable : ∀ x,F n x∈S ↔ x∈S
  cycle : p.IsCycleOn (↑S:Set (State n))
  untouched : ∀ x,x∉S ∨ partner d x∉S  →  p x=F n x
  depths : ∀ x∉D.core,d (F n x)=d x
  rootdepth : ∀ x∈D.core,d x=D.d x
  valid : ∀ x,Valid p d x

noncomputable def initDepth {n:Nat} (D:CoreSpec n) (x:State n) : Fin 3 :=
  if x∈D.core then D.d x else 0

theorem partner_same {n:Nat} {d e:State n → Fin 3} {x:State n} (h:d x=e x) :
    partner d x=partner e x := by simp [partner,h]

theorem init {n:Nat} (D:CoreSpec n) : Inv D D.core D.p (initDepth D) := by
  classical
  have hC : ∀ x∈D.core,initDepth D x=D.d x:=fun x hx=>if_pos hx
  refine ⟨fun _ h=>h,D.stable,D.cycle,?_,?_,hC,?_⟩
  · intro x h
    by_cases hx:x∈D.core
    · have h2:partner (initDepth D) x∉D.core:=h.resolve_left (by simp [hx])
      rcases D.valid x hx with h|h
      · exact h.1
      · have hp:D.p x∈D.core:=D.cycle.1.mapsTo hx
        rw [h.1] at hp
        have hp':partner D.d x∈D.core:=(D.stable _).1 hp
        exact False.elim (h2 (by rw [partner_same (hC x hx)]; exact hp'))
    · exact D.outside x hx
  · intro x hx
    have hF:F n x∉D.core:=fun h=>hx ((D.stable x).1 h)
    simp only [initDepth,if_neg hx,if_neg hF]
  · intro x
    by_cases hx:x∈D.core
    · have hp:D.p x∈D.core:=D.cycle.1.mapsTo hx
      have H:=D.valid x hx
      unfold Valid at *
      rw [hC _ hp,hC _ hx,partner_same (hC x hx)]
      exact H
    · have hF:F n x∉D.core:=fun h=>hx ((D.stable x).1 h)
      exact Or.inl ⟨D.outside x hx,by rw [D.outside x hx]; simp only [initDepth,if_neg hx,if_neg hF]⟩

theorem same_mem {n:Nat} {S:Finset (State n)} (hs:∀ x,F n x∈S ↔ x∈S)
    {x y:State n} (h:(F n).SameCycle x y) : x∈S ↔ y∈S := by
  constructor
  · intro hx
    exact cycle_reach (orbit_cycle (F n) x) (fun z=>z∈S) (fun z _ hz=>(hs z).2 hz)
      x (orbit_mem _ _) y ((mem_orbit _ _ _).2 h) hx
  · intro hy
    exact cycle_reach (orbit_cycle (F n) y) (fun z=>z∈S) (fun z _ hz=>(hs z).2 hz)
      y (orbit_mem _ _) x ((mem_orbit _ _ _).2 h.symm) hy

theorem same_depth {n:Nat} {D:CoreSpec n} {S:Finset (State n)} {p:Perm (State n)} {d:State n → Fin 3}
    (I:Inv D S p d) {x y:State n} (hx:x∉D.core) (h:(F n).SameCycle x y) : d x=d y := by
  exact cycle_reach (orbit_cycle (F n) x) (fun z=>d x=d z) (fun z hz hz' => by
    have H:z∉D.core:=fun H=>hx ((same_mem D.stable ((mem_orbit _ _ _).1 hz)).2 H)
    rw [I.depths z H]; exact hz')
    x (orbit_mem _ _) y ((mem_orbit _ _ _).2 h) rfl

theorem crossing {n:Nat} {D:CoreSpec n} {S:Finset (State n)} {p:Perm (State n)} {d:State n → Fin 3}
    (I:Inv D S p d) (hS:S≠Finset.univ) : ∃ a, a∈S ∧ partner d a∉S := by
  classical
  by_contra! H
  have rootClosed : ∀ x∈D.core,D.p x=F n x  →  partner D.d x∈S := by
    intro x hx _
    rw [←partner_same (I.rootdepth x hx)]
    exact H x (I.contains hx)
  have regular : ∀ x∈S,x∉D.core  →  ∀ e:Fin 3,changeHead x e∈S := by
    intro x hx hxC e
    let v:=changeHead x e
    let t:=d x-(head v+1)
    let x':=translateT x t
    let v':=translateT v t
    have hx':x'∈S:=(same_mem I.stable (translate_cycle x t)).1 hx
    have Hd:d x'=d x:=(same_depth I hxC (translate_cycle x t)).symm
    have Hhead:head v'+1=d x:=by
      change (v 0+t)+1=d x
      change (head v+(d x-(head v+1)))+1=d x
      abel
    have E:v'=partner d x':=by
      unfold partner
      rw [Hd]
      have J:changeHead x' e=v':=translate_comm x t e
      have He:head v'=head x'+e:=by rw [←J,head_change]
      rw [←Hhead,He]
      have C:head x'+e+1-(head x'+1)=e:=by abel
      rw [C,J]
    have Hv:v'∈S:=by rw [E]; exact H x' hx'
    exact (same_mem I.stable (translate_cycle v t)).2 Hv
  have rootAll:=D.boundary S I.contains I.stable rootClosed regular
  exact hS (connected n S (I.contains D.root_mem) I.stable (fun x hx e=>by
    by_cases h:x∈D.core
    · exact rootAll x h e
    · exact regular x hx h e))

theorem extend {n:Nat} {D:CoreSpec n} {S:Finset (State n)} {p:Perm (State n)} {d:State n → Fin 3}
    (I:Inv D S p d) (hS:S≠Finset.univ) :
    ∃ U q e, S ⊂ U ∧ Inv D U q e := by
  classical
  obtain ⟨a,ha,hb⟩:=crossing I hS
  let b:=partner d a
  let T:=orbit (F n) b
  let U:=S∪T
  let q:=p*swap a b
  let e:State n → Fin 3:=fun x=>if x∈T then head a+1 else d x
  have hbT:b∈T:=orbit_mem _ _
  have dis:Disjoint S T:=orbit_disjoint I.stable hb
  have aT:a∉T:=fun h=>Finset.disjoint_left.mp dis ha h
  have stableT:∀ x,F n x∈T ↔ x∈T:=fun x=>by simp only [T,mem_orbit,sameCycle_apply_right]
  have pT:∀ x∈T,p x=F n x:=fun x hx=>I.untouched x (Or.inl (fun h=>Finset.disjoint_left.mp dis h hx))
  have pA:p a=F n a:=I.untouched a (Or.inr hb)
  have pB:p b=F n b:=pT b hbT
  have qA:q a=F n b:=by simp [q,mul_apply,pB]
  have qB:q b=F n a:=by simp [q,mul_apply,pA]
  have qOther:∀ x,x≠a  →  x≠b  →  q x=p x:=by intro x h1 h2; simp [q,mul_apply,swap_apply_of_ne_of_ne h1 h2]
  have eT:∀ x∈T,e x=head a+1:=fun x h=>if_pos h
  have eN:∀ x∉T,e x=d x:=fun x h=>if_neg h
  have faT:F n a∉T:=fun h=>aT ((stableT a).1 h)
  have pEA:partner e a=b:=partner_same (eN _ aT)
  have pEB:partner e b=a:=partner_reverse d a b rfl e (eT _ hbT)
  have coreT:∀ x∈D.core,x∉T:=fun x hx hT=>Finset.disjoint_left.mp dis (I.contains hx) hT
  refine ⟨U,q,e,?_,?_⟩
  · change S ⊂ S∪T
    apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨Finset.subset_union_left,fun h=>hb (h ▸ Finset.mem_union_right S hbT)⟩
  refine ⟨fun x hx=>Finset.mem_union_left T (I.contains hx),?_,?_,?_,?_,?_,?_⟩
  · intro x
    simp only [U,Finset.mem_union]
    rw [I.stable,stableT]
  · exact BinaryJoin.join I.cycle (agrees_cycle (orbit_cycle (F n) b) pT) dis ha hbT
  · intro x hx
    by_cases hxa:x=a
    · subst x
      rcases hx with hx|hx
      · exact False.elim (hx (Finset.mem_union_left T ha))
      · rw [pEA] at hx
        exact False.elim (hx (Finset.mem_union_right S hbT))
    · by_cases hxb:x=b
      · subst x
        rcases hx with hx|hx
        · exact False.elim (hx (Finset.mem_union_right S hbT))
        · rw [pEB] at hx
          exact False.elim (hx (Finset.mem_union_left T ha))
      · rw [qOther x hxa hxb]
        by_cases hs:x∉S
        · exact I.untouched x (Or.inl hs)
        · have hxS:x∈S:=by simpa using hs
          have hxT:x∉T:=fun h=>Finset.disjoint_left.mp dis hxS h
          have hP:partner e x=partner d x:=partner_same (eN _ hxT)
          rcases hx with hx|hx
          · exact False.elim (hx (Finset.mem_union_left T hxS))
          · rw [hP] at hx
            exact I.untouched x (Or.inr (fun h=>hx (Finset.mem_union_left T h)))
  · intro x hx
    by_cases h:x∈T
    · rw [eT _ ((stableT x).2 h),eT _ h]
    · rw [eN _ (fun h' => h ((stableT x).1 h')),eN _ h,I.depths x hx]
  · intro x hx
    rw [eN _ (coreT x hx),I.rootdepth x hx]
  · intro x
    by_cases hxa:x=a
    · subst x
      exact Or.inr ⟨by rw [qA,pEA],by rw [qA,eT _ ((stableT b).2 hbT)]⟩
    · by_cases hxb:x=b
      · subst x
        refine Or.inr ⟨by rw [qB,pEB],?_⟩
        rw [qB,eN _ faT]
        have H: d (F n a)=d a := by
          rcases I.valid a with h|h
          · have J:=h.2; rwa [pA] at J
          · have E : a=b := (F n).injective (pA.symm.trans h.1)
            exact False.elim (hb (by change b∈S; rw [←E]; exact ha))
        rw [H]
        exact (partner_head d a).symm
      · by_cases hx:x∈T
        · exact Or.inl ⟨by rw [qOther x hxa hxb,pT x hx],by rw [qOther x hxa hxb,pT x hx,eT _ ((stableT x).2 hx),eT _ hx]⟩
        · have hpx:p x∉T:=by
            intro h
            by_cases hs:x∈S
            · exact Finset.disjoint_left.mp dis (I.cycle.1.mapsTo hs) h
            · rw [I.untouched x (Or.inl hs)] at h
              exact hx ((stableT x).1 h)
          unfold Valid
          rw [qOther x hxa hxb,eN _ hpx,eN _ hx,partner_same (eN _ hx)]
          exact I.valid x

theorem all {n:Nat} (D:CoreSpec n) : ∃ p d, Inv D Finset.univ p d := by
  classical
  let C:Finset (Finset (State n)):=Finset.univ.filter (fun S=>∃ p d,Inv D S p d)
  have hC:C.Nonempty:=⟨D.core,by simp [C];exact ⟨D.p,initDepth D,init D⟩⟩
  obtain ⟨S,hs,hmax⟩:=Finset.exists_max_image C Finset.card hC
  have H:∃ p d,Inv D S p d := by simpa [C] using hs
  obtain ⟨p,d,I⟩:=H
  by_cases he:S=Finset.univ
  · exact ⟨p,d,he ▸ I⟩
  · obtain ⟨U,q,e,hsub,IU⟩:=extend I he
    have hUC:U∈C:=by simp [C];exact ⟨q,e,IU⟩
    exact False.elim (not_lt_of_ge (hmax U hUC) (Finset.card_lt_card hsub))

end TernaryGreedy

/-! Module TernaryFinal -/


namespace TernaryFinal
open Equiv Equiv.Perm TernaryRegister TernaryGreedy N2Block

def hist {n:Nat} (s:State n) (a:Fin 3) : Int := ∑ i, if s i=a then 1 else 0

def pot {n:Nat} (d:State n → Fin 3) (s:State n) (a:Fin 3) : Int :=
  hist s a + if d s=a then 1 else 0

theorem hist_append {n:Nat} (s:State n) (b a:Fin 3) :
    hist (append s b) a=hist s a-(if head s=a then 1 else 0)+(if b=a then 1 else 0) := by
  unfold head hist
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  simp only [append,Fin.snoc_castSucc,Fin.snoc_last]
  rw [add_comm (if s 0=a then (1:Int) else 0) _,add_sub_cancel_right]

theorem hist_bound {n:Nat} (s:State n) (a:Fin 3) : 0 ≤ hist s a ∧ hist s a ≤ n+1 := by
  unfold hist
  refine ⟨Finset.sum_nonneg (fun i _=>by split <;> omega),?_⟩
  calc
    _  ≤  ∑ _i:Fin (n+1), (1:Int) := Finset.sum_le_sum (fun i _=>by split <;> omega)
    _ = _ := by simp

theorem hist_top {n:Nat} (s:State n) (a:Fin 3) (h:hist s a=n+1) : s=fun _=>a := by
  funext i
  by_contra! hno
  have Hcard : ((Finset.univ.filter (fun j:Fin (n+1)=>s j=a)).card:Int)=n+1 := by simpa [hist] using h
  have Hsub : (Finset.univ.filter (fun j:Fin (n+1)=>s j=a))⊆Finset.univ.erase i := by
    intro j hj
    simp at hj
    exact Finset.mem_erase.mpr ⟨fun he=>by subst j; exact hno hj,Finset.mem_univ _⟩
  have Hle:=Finset.card_le_card Hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)] at Hle
  simp at Hle
  omega

theorem pot_bound {n:Nat} {D:CoreSpec n} {p:Perm (State n)} {d:State n → Fin 3}
    (I:TernaryGreedy.Inv D Finset.univ p d) (s:State n) (a:Fin 3) :
    0 ≤ pot d s a ∧ pot d s a ≤ n+1 := by
  obtain ⟨lo,hi⟩:=hist_bound s a
  by_cases h:hist s a=n+1
  · have E:=hist_top s a h
    have hne:d s≠a:=by rw [E,I.rootdepth _ (D.pure_mem a)];exact D.pure_ne a
    simp [pot,hne,lo,hi]
  · unfold pot
    split <;> omega

theorem valid_append {n:Nat} {p:Perm (State n)} {d:State n → Fin 3} {s:State n}
    (h:Valid p d s) :
    p s=append s (head s+1) ∨ p s=append s (d s) := by
  rcases h with h|h
  · exact Or.inl h.1
  · exact Or.inr (h.1.trans (append_choice s (d s)).symm)

theorem pot_step {n:Nat} {p:Perm (State n)} {d:State n → Fin 3} {s:State n}
    (h:Valid p d s) (a:Fin 3) :
    pot d s a-pot d (p s) a = (if head s=a then 1 else 0)-(if head s+1=a then 1 else 0) := by
  unfold pot
  rcases h with h|h
  · rw [h.2,h.1,F_apply,hist_append]
    ring
  · have E:p s=append s (d s):=h.1.trans (append_choice s (d s)).symm
    rw [h.2,E,hist_append]
    ring

theorem shift {n:Nat} {D:CoreSpec n} {p:Perm (State n)} {d:State n → Fin 3}
    (I:TernaryGreedy.Inv D Finset.univ p d) (s:State n) (i:Fin n) :
    p s i.castSucc=s i.succ := by
  rcases valid_append (I.valid s) with H|H <;> rw [H] <;> simp [append]

theorem iter_shift {n:Nat} {D:CoreSpec n} {p:Perm (State n)} {d:State n → Fin 3}
    (I:TernaryGreedy.Inv D Finset.univ p d) (s:State n) (t:Nat) (i:Fin (n+1))
    (hi:i.val+t < n+1) : (p^t) s i=s ⟨i.val+t,hi⟩ := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [pow_succ',mul_apply]
    have H:i.val < n:=by omega
    let j:Fin n:=⟨i.val,H⟩
    have E:j.castSucc=i:=Fin.ext rfl
    calc
      p ((p^t) s) i = p ((p^t) s) j.castSucc := congrArg (p ((p^t) s)) E.symm
      _ = (p^t) s j.succ := shift I _ _
      _ = s ⟨j.succ.val+t,by simp [j];omega⟩ := ih j.succ (by simp [j];omega)
      _ = s ⟨i.val+(t+1),hi⟩ := by apply congrArg s; apply Fin.ext; simp [j]; omega

noncomputable def word {n:Nat} (p:Perm (State n)) (i:Nat) : Fin 3 :=
  head ((p^i) (root n))

theorem word_at {n:Nat} {D:CoreSpec n} {p:Perm (State n)} {d:State n → Fin 3}
    (I:TernaryGreedy.Inv D Finset.univ p d) (s:Nat) (t:Fin (n+1)) :
    word p (s+t.val)=((p^s) (root n)) t := by
  unfold word head
  rw [Nat.add_comm,pow_add,mul_apply,iter_shift I _ t.val 0 (by simpa using t.isLt)]
  apply congrArg ((p^s) (root n))
  apply Fin.ext
  simp

theorem debruijn {n:Nat} {D:CoreSpec n} {p:Perm (State n)} {d:State n → Fin 3}
    (I:TernaryGreedy.Inv D Finset.univ p d) : IsDeBruijn (n+1) 3 (word p) := by
  have hc:(Finset.univ : Finset (State n)).card=3^(n+1) := by simp [State,Fintype.card_fun]
  have hm:root n∈(Finset.univ : Finset (State n)):=Finset.mem_univ _
  refine ⟨?_,?_⟩
  · intro i
    unfold word
    rw [pow_add,mul_apply,←hc,I.cycle.pow_card_apply hm]
  · intro i j hi hj H
    have E : (p^i) (root n)=(p^j) (root n) := by
      funext t
      have h:=H t.val t.isLt
      rw [word_at I i t,word_at I j t] at h
      exact h
    have M: i ≡ j [MOD (Finset.univ : Finset (State n)).card] := (I.cycle.pow_apply_eq_pow_apply hm).1 E
    rw [hc] at M
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using M

theorem occ_diff {n:Nat} {D:CoreSpec n} {p:Perm (State n)} {d:State n → Fin 3}
    (I:TernaryGreedy.Inv D Finset.univ p d) (s L:Nat) (a:Fin 3) :
    (occ (word p) a s L:Int)-(occ (word p) (a-1) s L:Int)=
      pot d ((p^s) (root n)) a-pot d ((p^(s+L)) (root n)) a := by
  induction L with
  | zero => simp [occ_zero]
  | succ L ih =>
    rw [occ_succ,occ_succ,show s+(L+1)=(s+L)+1 by omega,pow_succ',mul_apply]
    have H:=pot_step (I.valid ((p^(s+L)) (root n))) a
    have Hiff:head ((p^(s+L)) (root n))+1=a ↔ head ((p^(s+L)) (root n))=a-1 :=
      eq_sub_iff_add_eq.symm
    by_cases h1:head ((p^(s+L)) (root n))=a <;>
      by_cases h2:head ((p^(s+L)) (root n))=a-1 <;>
      simp [word,h1,h2,Hiff] at H ⊢ <;> omega

theorem bound {n:Nat} {D:CoreSpec n} {p:Perm (State n)} {d:State n → Fin 3}
    (I:TernaryGreedy.Inv D Finset.univ p d) (s L:Nat) (a b:Fin 3) :
    occ (word p) a s L ≤ occ (word p) b s L+n+1 := by
  have hc:∀ x y:Fin 3,x=y∨x-1=y∨y-1=x:=by decide
  rcases hc a b with rfl|H|H
  · omega
  · have H1:=pot_bound I ((p^s) (root n)) a
    have H2:=pot_bound I ((p^(s+L)) (root n)) a
    have E:=occ_diff I s L a
    rw [H] at E
    omega
  · have H1:=pot_bound I ((p^s) (root n)) b
    have H2:=pot_bound I ((p^(s+L)) (root n)) b
    have E:=occ_diff I s L b
    rw [H] at E
    omega

theorem theorem_of_core {n:Nat} (D:CoreSpec n) :
    ∃ w:Nat → Fin 3, IsDeBruijn (n+1) 3 w ∧
      ∀ s L (a b:Fin 3), L ≤ 3^(n+1)  →  occ w a s L ≤ occ w b s L+n+1 := by
  obtain ⟨p,d,I⟩:=TernaryGreedy.all D
  exact ⟨word p,debruijn I,fun s L a b _=>bound I s L a b⟩

end TernaryFinal

/-! Module TernaryDelta -/


namespace TernaryDelta
open Equiv Equiv.Perm TernaryRegister

def delta {n:Nat} (s:State n) : State n :=
  fun i=>if h:i.val=0 then s (Fin.last n)-s 0-1 else
    s ⟨i.val-1,by have hi:=i.isLt;omega⟩-s i

def R (n:Nat) : Perm (State n) where
  toFun s:=append s (head s)
  invFun s:=Fin.cons (s (Fin.last n)) (fun i:Fin n=>s i.castSucc)
  left_inv s:=by
    funext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [append,head]
  right_inv s:=by
    funext i; refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,head]

@[simp] theorem R_apply {n:Nat} (s:State n) : R n s=append s (head s):=rfl

theorem delta_F {n:Nat} (hn:0 < n) (s:State n) :
    delta (F n s)=R n (delta s) := by
  funext i
  rw [F_apply,R_apply]
  change (if h:i.val=0 then (append s (head s+1)) (Fin.last n)-(append s (head s+1)) 0-1
    else (append s (head s+1)) ⟨i.val-1,by have hi:=i.isLt;omega⟩-(append s (head s+1)) i) =
      append (delta s) (head (delta s)) i
  rw [append_index (delta s)]
  by_cases h0:i.val=0
  · have E:i=0:=Fin.ext h0
    subst i
    rw [dif_pos (show (0:Fin (n+1)).val=0 from rfl),dif_pos (show (0:Fin (n+1)).val < n from hn),append_index s _ (Fin.last n),dif_neg (by simp),
      append_index s _ 0,dif_pos (show (0:Fin (n+1)).val < n from hn)]
    change s 0+1-s ⟨0+1,by omega⟩-1 = delta s ⟨0+1,by omega⟩
    unfold delta
    rw [dif_neg (by change (0+1:Nat)≠0; omega)]
    simp
    abel
  · rw [dif_neg h0]
    by_cases hN:i.val < n
    · rw [dif_pos hN,append_index s,append_index s]
      have Hi:i.val-1 < n:=by omega
      change (if h:i.val-1 < n then s ⟨i.val-1+1,by omega⟩ else head s+1) -
        (if h:i.val < n then s ⟨i.val+1,by omega⟩ else head s+1)=delta s ⟨i.val+1,by omega⟩
      rw [dif_pos Hi,dif_pos hN]
      unfold delta
      rw [dif_neg (by change i.val+1≠0;omega)]
      have E:(⟨i.val-1+1,by have hi:=i.isLt;omega⟩:Fin (n+1))=i:=Fin.ext (by simp;omega)
      have E':(⟨i.val+1-1,by have hi:=i.isLt;omega⟩:Fin (n+1))=i:=Fin.ext (by simp)
      rw [E,E']
    · rw [dif_neg hN,append_index s,append_index s]
      have E:i.val=n:=by have hi:=i.isLt;omega
      have H:i.val-1 < n:=by omega
      change (if h:i.val-1 < n then s ⟨i.val-1+1,by omega⟩ else head s+1) -
        (if h:i.val < n then s ⟨i.val+1,by omega⟩ else head s+1)=delta s 0
      rw [dif_pos H,dif_neg hN]
      have hI: (⟨i.val-1+1,by have hi:=i.isLt;omega⟩:Fin (n+1))=Fin.last n := by
        apply Fin.ext; simp; omega
      rw [hI]
      simp [delta,head]
      abel

theorem delta_rotate {n:Nat} (hn:0 < n) (s:State n) (t:Nat) :
    delta ((F n^t) s)=(R n^t) (delta s) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ',pow_succ',mul_apply,mul_apply,delta_F hn,ih]

theorem delta_translate {n:Nat} (s:State n) (d:Fin 3) : delta (translateT s d)=delta s := by
  funext i
  unfold delta translateT
  split <;> abel

theorem delta_eq {n:Nat} {s t:State n} (h:delta s=delta t) :
    t=translateT s (t 0-s 0) := by
  let d:=t 0-s 0
  have H : ∀ (k:Nat) (hk:k < n+1), t ⟨k,hk⟩=s ⟨k,hk⟩+d := by
    intro k
    induction k with
    | zero => intro hk; change t 0=s 0+(t 0-s 0); abel
    | succ k ih =>
      intro hk
      have E := congrFun h (⟨k+1,hk⟩:Fin (n+1))
      have hz : (k+1:Nat)≠0:=by omega
      change (if H:(k+1:Nat)=0 then s (Fin.last n)-s 0-1 else
        s ⟨k+1-1,by omega⟩-s ⟨k+1,hk⟩) =
        (if H:(k+1:Nat)=0 then t (Fin.last n)-t 0-1 else
        t ⟨k+1-1,by omega⟩-t ⟨k+1,hk⟩) at E
      rw [dif_neg hz,dif_neg hz] at E
      have E':s ⟨k,by omega⟩-s ⟨k+1,hk⟩=t ⟨k,by omega⟩-t ⟨k+1,hk⟩:=by simpa using E
      rw [ih (by omega)] at E'
      calc
        t ⟨k+1,hk⟩ = (s ⟨k,by omega⟩ - s ⟨k+1,hk⟩) - s ⟨k,by omega⟩ +
            s ⟨k+1,hk⟩ + t ⟨k+1,hk⟩ := by abel
        _ = (s ⟨k,by omega⟩+d-t ⟨k+1,hk⟩) - s ⟨k,by omega⟩ +
            s ⟨k+1,hk⟩ + t ⟨k+1,hk⟩ := by rw [E']
        _ = s ⟨k+1,hk⟩ + d := by abel
  funext i
  exact H i.val i.isLt

theorem same_of_delta {n:Nat} (hn:0 < n) {s t:State n} {k:Nat}
    (h:delta t=(R n^k) (delta s)) : (F n).SameCycle s t := by
  rw [←delta_rotate hn] at h
  obtain H:=delta_eq h.symm
  rw [H]
  exact SameCycle.rfl.pow_right.trans (translate_cycle _ _)

theorem change_index {n:Nat} (s:State n) (e:Fin 3) (i:Fin (n+1)) :
    changeHead s e i=if i.val=0 then s i+e else s i := by
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [changeHead]

def editAt {n:Nat} (s:State n) (r:Fin (n+1)) (e:Fin 3) : State n :=
  fun i=>if i=r then s i-e else if i=r+1 then s i+e else s i

theorem delta_change {n:Nat} (hn:0 < n) (s:State n) (e:Fin 3) :
    delta (changeHead s e)=editAt (delta s) 0 e := by
  funext i
  unfold delta editAt
  by_cases h0:i.val=0
  · have E:i=0:=Fin.ext h0
    subst i
    simp only [Fin.val_zero,dif_pos rfl,if_pos rfl,change_index]
    simp [Nat.ne_of_gt hn]
    abel
  · have hne:i≠0:=fun H=>h0 (congrArg Fin.val H)
    rw [dif_neg h0,if_neg hne]
    simp only [dif_neg h0]
    rw [change_index,change_index]
    by_cases h1:i.val=1
    · have E:i=1:=by
        apply Fin.ext
        change i.val=1 % (n+1)
        rw [Nat.mod_eq_of_lt (by omega:1 < n+1)]
        exact h1
      have Hp : (⟨i.val-1,by have hi:=i.isLt;omega⟩:Fin (n+1)).val=0 := by simp [h1]
      rw [if_pos Hp,if_neg h0,if_pos (by simpa using E)]
      abel
    · have Hp : (⟨i.val-1,by have hi:=i.isLt;omega⟩:Fin (n+1)).val≠0 := by simp;omega
      have Hi:i≠(0:Fin (n+1))+1 := by
        intro H; apply h1; rw [H]; simp [Fin.val_one,show 1 < n+1 by omega]
      rw [if_neg Hp,if_neg h0,if_neg Hi]

theorem R_index {n:Nat} (s:State n) (k:Nat) (i:Fin (n+1)) :
    (R n^k) s i=s ⟨(i.val+k) % (n+1),Nat.mod_lt _ (by omega)⟩ := by
  induction k generalizing i with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ',mul_apply,R_apply,append_index]
    split
    · rename_i h
      rw [ih]
      apply congrArg s
      apply Fin.ext
      simp
      congr 1; omega
    · rename_i h
      have E:i.val=n:=by have hi:=i.isLt;omega
      unfold head
      rw [ih]
      apply congrArg s
      apply Fin.ext
      simp [E,show n+(k+1)=n+1+k by omega,Nat.add_mod_left]

theorem R_fin_index {n:Nat} (s:State n) (k:Nat) (i:Fin (n+1)) :
    (R n^k) s i=s (i+⟨k % (n+1),Nat.mod_lt _ (by omega)⟩) := by
  rw [R_index]
  apply congrArg s
  apply Fin.ext
  simp [Fin.val_add,Nat.add_mod_mod]

theorem edit_rotate {n:Nat} (s:State n) (r:Fin (n+1)) (e:Fin 3) :
    (R n^r.val) (editAt s r e)=editAt ((R n^r.val) s) 0 e := by
  funext i
  rw [R_fin_index]
  have E : (⟨r.val % (n+1),Nat.mod_lt _ (by omega)⟩:Fin (n+1))=r :=
    Fin.ext (Nat.mod_eq_of_lt r.isLt)
  rw [E]
  unfold editAt
  have H1:i+r=r ↔ i=0 := by simp
  have H2:i+r=r+1 ↔ i=0+1 := by rw [add_comm r 1,zero_add,add_right_cancel_iff]
  simp only [H1,H2,R_fin_index,E]

theorem edit_same {n:Nat} (s:State n) (r:Fin (n+1)) (a b:Fin 3) :
    editAt (editAt s r a) r b = editAt s r (a+b) := by
  funext i
  unfold editAt
  split_ifs <;> abel

theorem edit_comm {n:Nat} (s:State n) (r t:Fin (n+1)) (a b:Fin 3) :
    editAt (editAt s r a) t b = editAt (editAt s t b) r a := by
  funext i
  unfold editAt
  split_ifs <;> abel

theorem rotate_edit_any {n:Nat} (s:State n) (r:Fin (n+1)) (k:Nat) (e:Fin 3) :
    (R n^k) (editAt s r e) =
      editAt ((R n^k) s) (r-⟨k % (n+1),Nat.mod_lt _ (by omega)⟩) e := by
  funext i
  rw [R_fin_index]
  unfold editAt
  let j:Fin (n+1):=⟨k % (n+1),Nat.mod_lt _ (by omega)⟩
  change (if i+j=r then s (i+j)-e else if i+j=r+1 then s (i+j)+e else s (i+j)) =
      (if i=r-j then (R n^k) s i-e else if i=r-j+1 then (R n^k) s i+e else (R n^k) s i)
  rw [R_fin_index]
  have H:i+j=r ↔ i=r-j := eq_sub_iff_add_eq.symm
  have H':i+j=r+1 ↔ i=r-j+1 := by
    rw [←eq_sub_iff_add_eq]
    have E:r+1-j=r-j+1:=by abel
    rw [E]
  simp only [H,H']
  rfl

end TernaryDelta

/-! Module TernaryCoreIndex -/


set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace TernaryCoreIndex
open Equiv Equiv.Perm TernaryRegister TernaryDelta
abbrev Ix (n:Nat):=Fin 4 × Fin 3 × Fin (n+1)

def rLast (n:Nat) : Fin (n+1):=Fin.last n
def r1 (n:Nat) (hn:3  ≤  n) : Fin (n+1):=⟨n-1,by omega⟩
def r2 (n:Nat) (hn:3  ≤  n) : Fin (n+1):=⟨n-2,by omega⟩

def seed (n:Nat) (g:Fin 4) : State n := fun i=>
  if i.val=n then 1 else if i.val=n-1 ∧ g=1 then 2
  else if i.val=n-2 ∧ g=2 then 2 else if i.val=n-2 ∧ g=3 then 1 else 0

def D (n:Nat) (g:Fin 4) : State n := fun i=>
  if g=0 then (if i.val=n then 2 else 0)
  else if g=1 then (if i.val=n-1 ∨ i.val=n then 1 else 0)
  else if g=2 then (if i.val=n-2 then 1 else if i.val=n-1 ∨ i.val=n then 2 else 0)
  else (if i.val=n-1 then 1 else if i.val=n-2 ∨ i.val=n then 2 else 0)

def word {n:Nat} (x:Ix n) : State n := translateT ((F n ^ x.2.2.val) (seed n x.1)) x.2.1

theorem delta_seed (n:Nat) (hn:3  ≤  n) (g:Fin 4) : delta (seed n g)=D n g := by
  funext i
  have hi:=i.isLt
  fin_cases g <;>
    by_cases h0:i.val=0 <;> by_cases h1:i.val=n-2 <;>
    by_cases h2:i.val=n-1 <;> by_cases h3:i.val=n
  all_goals (try omega)
  all_goals simp [delta,seed,D,h0,h1,h2,h3] <;> (try split_ifs) <;> first | omega | decide

theorem delta_word {n:Nat} (hn:3  ≤  n) (x:Ix n) :
    delta (word x)= (R n^x.2.2.val) (D n x.1) := by
  rw [word,delta_translate,delta_rotate (by omega),delta_seed n hn]

theorem F_translate {n:Nat} (s:State n) (q:Fin 3) : F n (translateT s q)=translateT (F n s) q := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,translateT,head,add_assoc,add_comm,add_left_comm]

def next {n:Nat} (x:Ix n) : Ix n :=
  if h:x.2.2.val=n then (x.1,x.2.1+1,0) else
    (x.1,x.2.1,⟨x.2.2.val+1,by have H:=x.2.2.isLt;omega⟩)

def prev {n:Nat} (x:Ix n) : Ix n :=
  if h:x.2.2.val=0 then (x.1,x.2.1-1,Fin.last n) else
    (x.1,x.2.1,⟨x.2.2.val-1,by have H:=x.2.2.isLt;omega⟩)

theorem prev_next {n:Nat} (hn:0  <  n) (x:Ix n) : prev (next x)=x := by
  rcases x with ⟨g,q,r⟩
  unfold next prev
  dsimp
  split
  · rename_i h
    simp [show r=Fin.last n from Fin.ext h]
  · rename_i h
    dsimp

theorem next_prev {n:Nat} (hn:0  <  n) (x:Ix n) : next (prev x)=x := by
  rcases x with ⟨g,q,r⟩
  unfold next prev
  dsimp
  split
  · rename_i h
    simp [show r=0 from Fin.ext h]
  · rename_i h
    dsimp
    have H:r.val-1≠n:=by have hh:=r.isLt;omega
    rw [dif_neg H]
    congr <;> omega

def N (n:Nat) (hn:0  <  n) : Perm (Ix n):=⟨next,prev,prev_next hn,next_prev hn⟩

theorem word_next {n:Nat} (hn:0  <  n) (x:Ix n) : word (next x)=F n (word x) := by
  rcases x with ⟨g,q,r⟩
  unfold word
  change translateT ((F n ^ (next (g,q,r)).2.2.val) (seed n (next (g,q,r)).1)) (next (g,q,r)).2.1 = F n (translateT ((F n^r.val) (seed n g)) q)
  rw [F_translate]
  unfold next
  dsimp
  split
  · rename_i h
    simp only [Fin.val_zero,pow_zero,Equiv.Perm.one_apply]
    have E : F n ((F n ^ r.val) (seed n g)) = translateT (seed n g) 1 := by
      rw [←mul_apply,←pow_succ',h,pow_translate]
    change translateT (seed n g) (q+1) = translateT (F n ((F n^r.val) (seed n g))) q
    rw [E]
    funext i
    simp [translateT,add_assoc,add_comm,add_left_comm]
  · rename_i h
    dsimp
    rw [pow_succ',mul_apply]
    rfl

def marker {n:Nat} (s:State n) (i:Fin (n+1)) : Prop := s i≠0 ∧ s (i-1)=0

def start (n:Nat) (hn:3  ≤  n) (g:Fin 4) : Fin (n+1):=
  if g=0 then rLast n else if g=1 then r1 n hn else r2 n hn

theorem val_prev {n:Nat} (hn:0  <  n) (i:Fin (n+1)) :
    (i-1).val=if i.val=0 then n else i.val-1 := by
  have H:(1:Fin (n+1)).val=1:=by change 1 % (n+1)=1;exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_sub,H]
  split
  · rename_i h
    rw [h]
    simp [Nat.mod_eq_of_lt (show n  <  n+1 by omega)]
  · rename_i h
    rw [show n+1-1+i.val=n+1+(i.val-1) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by have H:=i.isLt;omega)]

theorem val_next {n:Nat} (hn:0  <  n) (i:Fin (n+1)) :
    (i+1).val=if i.val=n then 0 else i.val+1 := by
  have H:(1:Fin (n+1)).val=1:=by change 1 % (n+1)=1;exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add,H]
  split
  · rename_i h; simp [h]
  · rename_i h
    rw [Nat.mod_eq_of_lt (by have H:=i.isLt;omega)]

theorem D_nonzero {n:Nat} (hn:3  ≤  n) (g:Fin 4) (i:Fin (n+1)) :
    D n g i≠0 ↔ (start n hn g).val  ≤  i.val := by
  have hi:=i.isLt
  fin_cases g <;> simp [D,start,rLast,r1,r2] <;> try split_ifs <;> simp_all <;> omega
  all_goals omega

theorem start_pos {n:Nat} (hn:3  ≤  n) (g:Fin 4) : 0  <  (start n hn g).val := by
  fin_cases g <;> simp [start,rLast,r1,r2] <;> omega

theorem marker_D {n:Nat} (hn:3  ≤  n) (g:Fin 4) (i:Fin (n+1)) :
    marker (D n g) i ↔ i=start n hn g := by
  unfold marker
  rw [D_nonzero hn]
  have H : D n g (i-1)=0 ↔ ¬ (start n hn g).val  ≤  (i-1).val := by
    rw [←D_nonzero hn]; simp
  rw [H,val_prev (by omega)]
  have hs:=start_pos hn g
  have hi:=i.isLt
  rw [show (i=start n hn g) ↔ i.val=(start n hn g).val from Fin.ext_iff]
  split <;> omega

theorem D_start {n:Nat} (hn:3  ≤  n) (g:Fin 4) :
    D n g (start n hn g) = if g=0∨g=3 then 2 else 1 := by
  fin_cases g <;> simp [D,start,rLast,r1,r2] <;> (try split_ifs) <;> first | omega | decide

theorem D_next_start {n:Nat} (hn:3  ≤  n) (g:Fin 4) :
    D n g (start n hn g+1) = if g=0 then 0 else if g=2 then 2 else 1 := by
  fin_cases g <;> simp [D,start,rLast,r1,r2,val_next (by omega:0  <  n)] <;> (try split_ifs) <;> first | omega | decide

theorem marker_signature {n:Nat} (hn:3  ≤  n) (g h:Fin 4)
    (h1:D n g (start n hn g)=D n h (start n hn h))
    (h2:D n g (start n hn g+1)=D n h (start n hn h+1)) : g=h := by
  rw [D_start hn,D_start hn] at h1
  rw [D_next_start hn,D_next_start hn] at h2
  fin_cases g <;> fin_cases h <;> simp_all

theorem rotated_D_index {n:Nat} (g:Fin 4) (r i:Fin (n+1)) :
    (R n^r.val) (D n g) i = D n g (i+r) := by
  rw [R_fin_index]
  congr 1
  apply Fin.ext
  simp [Fin.val_add,Nat.mod_eq_of_lt r.isLt]

theorem words_injective {n:Nat} (hn:3  ≤  n) : Function.Injective (@word n) := by
  intro x y H
  rcases x with ⟨g,q,r⟩
  rcases y with ⟨h,v,t⟩
  have HD := congrArg delta H
  rw [delta_word hn,delta_word hn] at HD
  have E : ∀ i, D n g (i+r)=D n h (i+t) := by
    intro i
    have J:=congrFun HD i
    exact (rotated_D_index g r i).symm.trans (J.trans (rotated_D_index h t i))
  let i:=start n hn g-r
  have Hi:i+r=start n hn g:=by simp [i]
  have Hm:marker (D n g) (i+r):=(marker_D hn g _).2 Hi
  have hA : D n g (i+r)=D n h (i+t):=E i
  have hB : D n g ((i+r)-1)=D n h ((i+t)-1) := by
    have J:=E (i-1)
    have Hr:(i-1)+r=(i+r)-1:=by abel
    have Ht:(i-1)+t=(i+t)-1:=by abel
    rwa [Hr,Ht] at J
  have Hm':marker (D n h) (i+t):=by
    unfold marker at *
    rw [←hA,←hB]
    exact Hm
  have Ht:i+t=start n hn h:=(marker_D hn h _).1 Hm'
  have hs1:D n g (start n hn g)=D n h (start n hn h):=by rwa [Hi,Ht] at hA
  have hs2:D n g (start n hn g+1)=D n h (start n hn h+1):=by
    have J:=E (i+1)
    have J1:(i+1)+r=(i+r)+1:=by abel
    have J2:(i+1)+t=(i+t)+1:=by abel
    rwa [J1,J2,Hi,Ht] at J
  have gh:=marker_signature hn g h hs1 hs2
  subst h
  have rt:r=t:=add_left_cancel (Hi.trans Ht.symm)
  subst t
  have J:=congrFun H 0
  change ((F n^r.val) (seed n g)) 0+q=((F n^r.val) (seed n g)) 0+v at J
  have qv:=add_left_cancel J
  subst v
  rfl

end TernaryCoreIndex

/-! Module TernaryCoreStep -/


namespace TernaryCoreStep
open Equiv Equiv.Perm TernaryRegister TernaryCoreIndex TernaryGreedy

def triG : Perm (Fin 4) := swap 0 2 * swap 0 3

def tri (n:Nat) (hn:3 ≤ n) : Perm (Ix n) where
  toFun x:=if x.2.2=r2 n hn then (triG x.1,x.2) else x
  invFun x:=if x.2.2=r2 n hn then (triG.symm x.1,x.2) else x
  left_inv x:=by
    by_cases h:x.2.2=r2 n hn <;> simp [h]
  right_inv x:=by
    by_cases h:x.2.2=r2 n hn <;> simp [h]

def A0 (n:Nat) (hn:3 ≤ n) : Ix n := (0,0,r1 n hn)
def A1 (n:Nat) (hn:3 ≤ n) : Ix n := (1,0,r1 n hn)
def B0 (n:Nat) : Ix n := (0,2,rLast n)
def B1 (n:Nat) (hn:3 ≤ n) : Ix n := (1,2,r1 n hn)
def C0 (n:Nat) : Ix n := (1,0,rLast n)
def C1 (n:Nat) (hn:3 ≤ n) : Ix n := (2,0,r1 n hn)

def sigma (n:Nat) (hn:3 ≤ n) : Perm (Ix n) :=
  swap (C0 n) (C1 n hn) * swap (B0 n) (B1 n hn) * swap (A0 n hn) (A1 n hn) * tri n hn

def G (n:Nat) (hn:3 ≤ n) : Perm (Ix n) := N n (by omega) * sigma n hn

def depth {n:Nat} (x:Ix n) : Fin 3 :=
  if x.1=1 then 1 else
    (if x.1=0 then 2 else if x.1=2 then 1 else 0) + x.2.1 +
      (if x.2.2.val ≤ n-2 then 0 else 1)

-- Equivalent piecewise description for direct verification.
def sigmaMap (n:Nat) (hn:3 ≤ n) (x:Ix n) : Ix n :=
  if x.2.2=r2 n hn then (triG x.1,x.2)
  else if x=A0 n hn then A1 n hn else if x=A1 n hn then A0 n hn
  else if x=B0 n then B1 n hn else if x=B1 n hn then B0 n
  else if x=C0 n then C1 n hn else if x=C1 n hn then C0 n
  else x

theorem r_ne (n:Nat) (hn:3 ≤ n) :
    r2 n hn≠r1 n hn ∧ r2 n hn≠rLast n ∧ r1 n hn≠rLast n := by
  constructor
  · intro h; have E:=congrArg Fin.val h; change n-2=n-1 at E;omega
  · constructor
    · intro h; have E:=congrArg Fin.val h; change n-2=n at E;omega
    · intro h; have E:=congrArg Fin.val h; change n-1=n at E;omega

theorem sigma_eq (n:Nat) (hn:3 ≤ n) (x:Ix n) : sigma n hn x=sigmaMap n hn x := by
  have H:=r_ne n hn
  rcases x with ⟨g,q,r⟩
  by_cases hr:r=r2 n hn
  · subst r
    simp [sigma,sigmaMap,tri,mul_apply,swap_apply_def,A0,A1,B0,B1,C0,C1,H.1,H.2.1]
  · simp [sigma,sigmaMap,tri,mul_apply,swap_apply_def,hr]
    split_ifs <;> simp_all [A0,A1,B0,B1,C0,C1] <;> grind

theorem G_eq (n:Nat) (hn:3 ≤ n) (x:Ix n) : G n hn x=next (sigmaMap n hn x) := by
  change next (sigma n hn x)=_
  rw [sigma_eq]

theorem word_index {n:Nat} (x:Ix n) (i:Fin (n+1)) :
    word x i =
    (if h:i.val+x.2.2.val < n+1 then seed n x.1 ⟨i.val+x.2.2.val,h⟩
      else seed n x.1 ⟨i.val+x.2.2.val-(n+1),by have hi:=i.isLt;have hr:=x.2.2.isLt;omega⟩+1)+x.2.1 := by
  unfold word translateT
  rw [pow_index (seed n x.1) x.2.2.val (by have h:=x.2.2.isLt;omega)]

theorem word_head {n:Nat} (x:Ix n) : head (word x)=seed n x.1 x.2.2+x.2.1 := by
  unfold head
  rw [word_index]
  simp [x.2.2.isLt]

end TernaryCoreStep

/-! Module TernaryCoreEval -/


namespace TernaryCoreEval
open Equiv Equiv.Perm TernaryCoreIndex TernaryCoreStep

theorem sigma_r2 (n:Nat) (hn:3  ≤  n) (g:Fin 4) (q:Fin 3) :
    sigmaMap n hn (g,q,r2 n hn)=(triG g,q,r2 n hn) := by simp [sigmaMap]

def sig_r1 (n:Nat) (hn:3  ≤  n) (g:Fin 4) (q:Fin 3) : Ix n :=
    if g=0 ∧ q=0 then A1 n hn
    else if g=1 ∧ q=0 then A0 n hn
    else if g=1 ∧ q=2 then B0 n
    else if g=2 ∧ q=0 then C0 n
    else (g,q,r1 n hn)

theorem sigma_r1 (n:Nat) (hn:3  ≤  n) (g:Fin 4) (q:Fin 3) :
    sigmaMap n hn (g,q,r1 n hn)=sig_r1 n hn g q := by
  have H:=r_ne n hn
  simp [sigmaMap,sig_r1,A0,A1,B0,B1,C0,C1,H.1.symm,H.2.2]

def sig_last (n:Nat) (hn:3  ≤  n) (g:Fin 4) (q:Fin 3) : Ix n :=
    if g=0 ∧ q=2 then B1 n hn
    else if g=1 ∧ q=0 then C1 n hn
    else (g,q,rLast n)

theorem sigma_last (n:Nat) (hn:3  ≤  n) (g:Fin 4) (q:Fin 3) :
    sigmaMap n hn (g,q,rLast n)=sig_last n hn g q := by
  have H:=r_ne n hn
  simp [sigmaMap,sig_last,A0,A1,B0,B1,C0,C1,H.2.1.symm,H.2.2.symm]

theorem next_r2 (n:Nat) (hn:3  ≤  n) (g:Fin 4) (q:Fin 3) :
    next (g,q,r2 n hn)=(g,q,r1 n hn) := by
  unfold next
  split
  · rename_i h; have h' : n-2=n := h; omega
  · congr 2; apply Fin.ext; simp [r2,r1]; omega

theorem next_r1 (n:Nat) (hn:3  ≤  n) (g:Fin 4) (q:Fin 3) :
    next (g,q,r1 n hn)=(g,q,rLast n) := by
  unfold next
  split
  · rename_i h; have h' : n-1=n := h; omega
  · congr 2; apply Fin.ext; simp [r1,rLast]; omega

theorem next_last (n:Nat) (g:Fin 4) (q:Fin 3) :
    next (g,q,rLast n)=(g,q+1,0) := by simp [next,rLast]

theorem next_early (n:Nat) (hn:3  ≤  n) (g:Fin 4) (q:Fin 3) (r:Fin (n+1))
    (h:r.val  <  n-2) : next (g,q,r)=(g,q,⟨r.val+1,by omega⟩) := by
  unfold next
  simp [show r.val≠n by omega]

end TernaryCoreEval

/-! Module TernaryCoreRank -/


namespace TernaryCoreRank
open Equiv Equiv.Perm TernaryRegister TernaryCoreIndex TernaryCoreStep TernaryCoreEval
set_option maxRecDepth 10000
set_option maxHeartbeats 0

-- Linear offsets measured from the initial switch (0,0,n-2).
def offsets (n:Nat) (g:Fin 4) (q:Fin 3) : List Int :=
  let N : Int := n+1
  match g.val,q.val with
  | 0,0 => [11*N+3,-N+3,5*N+4,2*N+4]
  | 0,1 => [3*N+4,3*N+4,6*N+5,6*N+5]
  | 0,2 => [7*N+5,7*N+5,N+3,N+3]
  | 1,0 => [2*N+4,2*N+4,2*N+4,5*N+4]
  | 1,1 => [9*N+4,9*N+4,9*N+4,9*N+4]
  | 1,2 => [10*N+4,10*N+4,10*N+4,N+4]
  | 2,0 => [5*N+4,5*N+4,8*N+5,5*N+5]
  | 2,1 => [6*N+5,6*N+5,3,3]
  | 2,2 => [N+3,N+3,4*N+4,4*N+4]
  | 3,0 => [8*N+5,8*N+5,-N+3,-N+3]
  | 3,1 => [3,3,3*N+4,3*N+4]
  | 3,2 => [4*N+4,4*N+4,7*N+5,7*N+5]
  | _,_ => []

def cat {n:Nat} (r:Fin (n+1)) : Nat :=
  if r.val  <  n-2 then 0 else if r.val=n-2 then 1 else if r.val=n-1 then 2 else 3

def rank {n:Nat} (x:Ix n) : Int := x.2.2.val+(offsets n x.1 x.2.1).getD (cat x.2.2) 0

theorem rank_bound {n:Nat} (hn:3  ≤  n) (x:Ix n) : 0  ≤  rank x ∧ rank x  <  12*(n+1:Nat) := by
  rcases x with ⟨g,q,r⟩
  have hr:=r.isLt
  fin_cases g <;> fin_cases q <;> simp [rank,offsets,cat] <;> split_ifs <;> (try simp) <;> omega

theorem rank_anchor {n:Nat} (hn:3  ≤  n) : rank (0,0,r2 n hn)=0 := by
  simp [rank,offsets,cat,r2]
  (try split_ifs) <;> (try simp_all) <;> omega

@[simp] theorem rank_r2 {n:Nat} (hn:3 ≤ n) (g:Fin 4) (q:Fin 3) :
    rank (g,q,r2 n hn) = (n-2:Nat)+(offsets n g q).getD 1 0 := by
  unfold rank
  have H:cat (r2 n hn)=1:=by simp [cat,r2]
  simp only [Prod.snd,Prod.fst,H]
  rfl
@[simp] theorem rank_r1 {n:Nat} (hn:3 ≤ n) (g:Fin 4) (q:Fin 3) :
    rank (g,q,r1 n hn) = (n-1:Nat)+(offsets n g q).getD 2 0 := by
  unfold rank
  have H:cat (r1 n hn)=2:=by simp [cat,r1,show ¬ n-1 < n-2 by omega,show n-1≠n-2 by omega]
  simp only [Prod.snd,Prod.fst,H]
  rfl
@[simp] theorem rank_last {n:Nat} (hn:3 ≤ n) (g:Fin 4) (q:Fin 3) :
    rank (g,q,rLast n) = (n:Nat)+(offsets n g q).getD 3 0 := by
  unfold rank
  have H:cat (rLast n)=3:=by simp [cat,rLast,show ¬ n < n-2 by omega,show n≠n-2 by omega,show n≠n-1 by omega]
  simp only [Prod.snd,Prod.fst,H]
  rfl
@[simp] theorem rank_zero {n:Nat} (hn:3 ≤ n) (g:Fin 4) (q:Fin 3) :
    rank (g,q,(0:Fin (n+1))) = (offsets n g q).getD 0 0 := by
  unfold rank
  have H:cat (0:Fin (n+1))=0:=by simp [cat,show 0 < n-2 by omega]
  simp only [Prod.snd,Prod.fst,H,Fin.val_zero,Nat.cast_zero,zero_add]
@[simp] theorem tri0 : triG 0=3 := by decide
@[simp] theorem tri1 : triG 1=1 := by decide
@[simp] theorem tri2 : triG 2=0 := by decide
@[simp] theorem tri3 : triG 3=2 := by decide
@[simp] theorem q0 : (0:Fin 3)+1=1 := by decide
@[simp] theorem q1 : (1:Fin 3)+1=2 := by decide
@[simp] theorem q2 : (2:Fin 3)+1=0 := by decide

theorem rank_step {n:Nat} (hn:3  ≤  n) (x:Ix n) :
    rank (G n hn x)=if rank x=12*(n+1:Nat)-1 then 0 else rank x+1 := by
  rcases x with ⟨g,q,r⟩
  have hr:=r.isLt
  have h21:n-2+1=n-1:=by omega
  have h10:n-1+1=n:=by omega
  have h20:n-2≠n:=by omega
  have h10':n-1≠n:=by omega
  have h21':n-2≠n-1:=by omega
  have hn0:0 < n-2:=by omega
  have hN:n-2 < n-1:=by omega
  have cat2:cat (r2 n hn)=1:=by simp [cat,r2]
  have cat1:cat (r1 n hn)=2:=by simp [cat,r1,show ¬ n-1 < n-2 by omega,show n-1≠n-2 by omega]
  have catL:cat (rLast n)=3:=by simp [cat,rLast,show ¬ n < n-2 by omega,show n≠n-2 by omega,show n≠n-1 by omega]
  have cat0:cat (0:Fin (n+1))=0:=by simp [cat,hn0]
  rw [G_eq]
  by_cases e2:r=r2 n hn
  · subst r
    rw [sigma_r2,next_r2]
    fin_cases g <;> fin_cases q <;>
      simp [rank_r2 hn,rank_r1 hn,offsets] <;> (try split_ifs) <;> omega
  · by_cases e1:r=r1 n hn
    · subst r
      rw [sigma_r1]
      fin_cases g <;> fin_cases q <;>
        simp [sig_r1,A0,A1,B0,C0,next_r1,next_last,rank_r1 hn,rank_last hn,rank_zero hn,offsets] <;>
        (try split_ifs) <;> omega
    · by_cases e0:r=rLast n
      · subst r
        rw [sigma_last]
        fin_cases g <;> fin_cases q <;>
          simp [sig_last,B1,C1,next_r1,next_last,rank_r1 hn,rank_last hn,rank_zero hn,offsets] <;>
          (try split_ifs) <;> omega
      · have hr2:r.val < n-2:=by
          have H0:r.val≠n:=fun he=>e0 (Fin.ext he)
          have H1:r.val≠n-1:=fun he=>e1 (Fin.ext he)
          have H2:r.val≠n-2:=fun he=>e2 (Fin.ext he)
          omega
        have HS:sigmaMap n hn (g,q,r)=(g,q,r):=by
          simp [sigmaMap,A0,A1,B0,B1,C0,C1,e2,e1,e0]
        rw [HS,next_early n hn g q r hr2]
        fin_cases g <;> fin_cases q <;>
          simp [rank,offsets,cat,hr2] <;>
          (try split_ifs) <;> (try simp) <;> omega

theorem G_cycle {n:Nat} (hn:3  ≤  n) : (G n hn).IsCycleOn (Set.univ:Set (Ix n)) := by
  let a : Ix n := (0,0,r2 n hn)
  have H : ∀ k:Nat,k < 12*(n+1)  →  rank ((G n hn^k) a)=k := by
    intro k
    induction k with
    | zero => intro _; simp [a,rank_anchor hn]
    | succ k ih =>
      intro hk
      rw [pow_succ',mul_apply,rank_step hn,ih (by omega)]
      rw [if_neg (by omega)]
      omega
  let f : Fin (12*(n+1))  →  Ix n := fun i=>(G n hn^i.val) a
  have hinj : Function.Injective f := by
    intro i j h
    have E:=congrArg rank h
    change rank ((G n hn^i.val) a)=rank ((G n hn^j.val) a) at E
    rw [H _ i.isLt,H _ j.isLt] at E
    exact Fin.ext (by omega)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj,by simp [Ix] ; omega⟩
  refine ⟨Set.bijOn_univ.mpr (G n hn).bijective,?_⟩
  intro x _ y _
  obtain ⟨i,hi⟩:=hbij.2 x
  obtain ⟨j,hj⟩:=hbij.2 y
  have Hx : (G n hn).SameCycle a x := hi ▸ SameCycle.rfl.pow_right
  have Hy : (G n hn).SameCycle a y := hj ▸ SameCycle.rfl.pow_right
  exact Hx.symm.trans Hy

end TernaryCoreRank

/-! Module TernaryCoreValid -/


namespace TernaryCoreValid
open Equiv Equiv.Perm TernaryRegister TernaryCoreIndex TernaryCoreStep TernaryCoreEval
set_option maxRecDepth 10000
set_option maxHeartbeats 0

@[simp] theorem tri0 : triG 0=3 := by decide
@[simp] theorem tri1 : triG 1=1 := by decide
@[simp] theorem tri2 : triG 2=0 := by decide
@[simp] theorem tri3 : triG 3=2 := by decide

theorem sigma_tail {n:Nat} (hn:3 ≤ n) (x:Ix n) (i:Fin n) :
    word (sigmaMap n hn x) i.succ = word x i.succ := by
  rcases x with ⟨g,q,r⟩
  have hr:=r.isLt
  have hi:=i.isLt
  have h21:n-2+1=n-1:=by omega
  have h10:n-1+1=n:=by omega
  have h20:n-2≠n:=by omega
  have h10':n-1≠n:=by omega
  have h21':n-2≠n-1:=by omega
  have hn0:0 < n-2:=by omega
  have hN:n-2 < n-1:=by omega
  have H:=r_ne n hn
  by_cases e2:r=r2 n hn
  · subst r
    rw [sigma_r2]
    fin_cases g <;> simp only [tri0,tri1,tri2,tri3]
    all_goals try rfl
    all_goals rw [word_index,word_index]
    all_goals simp [seed,r2,r1,rLast] <;> (try split_ifs) <;> first | omega | rfl | decide
  · by_cases e1:r=r1 n hn
    · subst r
      rw [sigma_r1]
      fin_cases g <;> fin_cases q <;> simp [sig_r1,A0,A1,B0,C0]
      all_goals rw [word_index,word_index]
      all_goals simp [seed,r2,r1,rLast] <;> (try split_ifs) <;> first | omega | rfl | decide
    · by_cases e0:r=rLast n
      · subst r
        rw [sigma_last]
        fin_cases g <;> fin_cases q <;> simp [sig_last,B1,C1]
        all_goals rw [word_index,word_index]
        all_goals simp [seed,r2,r1,rLast] <;> (try split_ifs) <;> first | omega | rfl | decide
      · have HS:sigmaMap n hn (g,q,r)=(g,q,r):=by
          simp [sigmaMap,A0,A1,B0,B1,C0,C1,e2,e1,e0]
        rw [HS]

theorem depth_valid {n:Nat} (hn:3 ≤ n) (x:Ix n) :
    (sigmaMap n hn x=x ∧ depth (next x)=depth x) ∨
    (depth x=head (word (sigmaMap n hn x))+1 ∧
      depth (next (sigmaMap n hn x))=head (word x)+1) := by
  rcases x with ⟨g,q,r⟩
  have hr:=r.isLt
  have h21:n-2+1=n-1:=by omega
  have h10:n-1+1=n:=by omega
  have h20:n-2≠n:=by omega
  have h10':n-1≠n:=by omega
  have h21':n-2≠n-1:=by omega
  have hn0:0 < n-2:=by omega
  have hN:n-2 < n-1:=by omega
  have H:=r_ne n hn
  have h2le:n-2 ≤ n-2:=le_rfl
  have h1le:¬n-1 ≤ n-2:=by omega
  have h0le:¬n ≤ n-2:=by omega
  have h00:0 ≤ n-2:=by omega
  have h2v:r2 n hn ≠ rLast n := H.2.1
  by_cases e2:r=r2 n hn
  · subst r
    rw [sigma_r2]
    fin_cases g <;> fin_cases q <;>
      simp only [tri0,tri1,tri2,tri3,next_r2] <;> simp [depth,word_head,seed,r2,r1,rLast,h2le,h1le,h0le,h00,h20,h21',h10'] <;>
      first | omega | decide
  · by_cases e1:r=r1 n hn
    · subst r
      rw [sigma_r1]
      fin_cases g <;> fin_cases q <;>
        simp [sig_r1,A0,A1,B0,C0,next_r1,next_last] <;> simp [depth,word_head,seed,r2,r1,rLast,h2le,h1le,h0le,h00,h20,h21',h10',show n-1≠n-2 by omega,show 0≠n by omega,show 0≠n-1 by omega,show 0≠n-2 by omega] <;>
        first | omega | decide
    · by_cases e0:r=rLast n
      · subst r
        rw [sigma_last]
        fin_cases g <;> fin_cases q <;>
          simp [sig_last,B1,C1,next_r1,next_last] <;> simp [depth,word_head,seed,r2,r1,rLast,h2le,h1le,h0le,h00,h20,h21',h10',show n-1≠n-2 by omega,show 0≠n by omega,show 0≠n-1 by omega,show 0≠n-2 by omega] <;>
          first | omega | decide
      · have hr2:r.val < n-2:=by
          have H0:r.val≠n:=fun he=>e0 (Fin.ext he)
          have H1:r.val≠n-1:=fun he=>e1 (Fin.ext he)
          have H2:r.val≠n-2:=fun he=>e2 (Fin.ext he)
          omega
        have HS:sigmaMap n hn (g,q,r)=(g,q,r):=by
          simp [sigmaMap,A0,A1,B0,B1,C0,C1,e2,e1,e0]
        left
        refine ⟨HS,?_⟩
        rw [next_early n hn g q r hr2]
        simp [depth,show r.val ≤ n-2 by omega,show r.val+1 ≤ n-2 by omega]

theorem word_sigma {n:Nat} (hn:3 ≤ n) (x:Ix n)
    (h:depth x=head (word (sigmaMap n hn x))+1) :
    word (sigmaMap n hn x) =
      changeHead (word x) (depth x-(head (word x)+1)) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · change head (word (sigmaMap n hn x)) = head (word x)+(depth x-(head (word x)+1))
    rw [h]
    abel
  · simp [changeHead,sigma_tail hn x j]

end TernaryCoreValid

/-! Module TernaryCore -/


namespace TernaryCore
set_option maxHeartbeats 0
set_option maxRecDepth 10000
open Equiv Equiv.Perm TernaryRegister TernaryCoreIndex TernaryCoreStep TernaryCoreRank TernaryCoreValid TernaryGreedy BinaryGreedy

noncomputable def core (n:Nat) : Finset (State n) := by
  classical
  exact Finset.univ.image (@word n)

theorem mem_core {n:Nat} (s:State n) : s∈core n ↔ ∃ x:Ix n,word x=s := by
  classical
  simp [core]

theorem word_mem {n:Nat} (x:Ix n) : word x∈core n := (mem_core _).2 ⟨x,rfl⟩

noncomputable def wordEquiv (n:Nat) (hn:3 ≤ n) : Ix n≃{s:State n // s∈core n} :=
  Equiv.ofBijective (fun x=>⟨word x,word_mem x⟩) ⟨fun x y h=>words_injective hn (congrArg Subtype.val h),by
    intro s
    obtain ⟨x,hx⟩:=(mem_core _).1 s.2
    exact ⟨x,Subtype.ext hx⟩⟩

noncomputable def p0 (n:Nat) (hn:3 ≤ n) : Perm (State n) := by
  classical
  exact F n * (sigma n hn).extendDomain (wordEquiv n hn)

noncomputable def d0 (n:Nat) (hn:3 ≤ n) (s:State n) : Fin 3 := by
  classical
  exact if h:s∈core n then depth ((wordEquiv n hn).symm ⟨s,h⟩) else 0

theorem p0_word {n:Nat} (hn:3 ≤ n) (x:Ix n) : p0 n hn (word x)=word (G n hn x) := by
  classical
  unfold p0
  rw [mul_apply,show word x=(wordEquiv n hn x).val from rfl,extendDomain_apply_image]
  change F n (word (sigma n hn x))=word (next (sigma n hn x))
  exact (word_next (by omega) _).symm

theorem d0_word {n:Nat} (hn:3 ≤ n) (x:Ix n) : d0 n hn (word x)=depth x := by
  classical
  unfold d0
  rw [dif_pos (word_mem x)]
  change depth ((wordEquiv n hn).symm ((wordEquiv n hn) x))=depth x
  rw [Equiv.symm_apply_apply]

theorem stable {n:Nat} (hn:3 ≤ n) (s:State n) : F n s∈core n ↔ s∈core n := by
  constructor
  · intro hs
    obtain ⟨x,hx⟩:=(mem_core _).1 hs
    have H:word (next (prev x))=F n (word (prev x)):=word_next (by omega) _
    rw [next_prev (by omega),hx] at H
    exact (mem_core _).2 ⟨prev x,(F n).injective H.symm⟩
  · intro hs
    obtain ⟨x,rfl⟩:=(mem_core _).1 hs
    exact (mem_core _).2 ⟨next x,word_next (by omega) _⟩

theorem outside {n:Nat} (hn:3 ≤ n) (s:State n) (h:s∉core n) : p0 n hn s=F n s := by
  classical
  unfold p0
  rw [mul_apply,extendDomain_apply_not_subtype _ _ h]

theorem cycle {n:Nat} (hn:3 ≤ n) : (p0 n hn).IsCycleOn (↑(core n):Set (State n)) := by
  classical
  let g:Perm (State n):=(G n hn).extendDomain (wordEquiv n hn)
  have H:= (G_cycle hn).extendDomain (wordEquiv n hn)
  have E : ((↑) ∘ wordEquiv n hn '' (Set.univ:Set (Ix n))) = (↑(core n):Set (State n)) := by
    ext s
    simp only [Set.mem_image,Set.mem_univ,true_and,Function.comp_apply]
    exact (mem_core s).symm
  rw [E] at H
  apply BinaryGreedy.agrees_cycle H
  intro s hs
  obtain ⟨x,rfl⟩:=(mem_core _).1 hs
  rw [p0_word hn]
  symm
  change (G n hn).extendDomain (wordEquiv n hn) ((wordEquiv n hn x).val)=_
  rw [extendDomain_apply_image]
  rfl

theorem pure_word {n:Nat} (hn:3 ≤ n) (a:Fin 3) :
    word (0,a-1,rLast n)=fun _=>a := by
  funext i
  rw [word_index]
  change (if h:i.val+n < n+1 then seed n 0 ⟨i.val+n,h⟩ else seed n 0 ⟨i.val+n-(n+1),by have hi:=i.isLt;omega⟩+1)+(a-1)=a
  by_cases h:i.val=0
  · simp [seed,h]
  · have hi:=i.isLt
    split
    · rename_i H; omega
    · simp [seed,show i.val+n-(n+1)=i.val-1 by omega,show i.val-1≠n by omega]

theorem pure_mem {n:Nat} (hn:3 ≤ n) (a:Fin 3) : (fun _=>a)∈core n :=
  (mem_core _).2 ⟨(0,a-1,rLast n),pure_word hn a⟩

theorem pure_ne {n:Nat} (hn:3 ≤ n) (a:Fin 3) : d0 n hn (fun _=>a)≠a := by
  rw [←pure_word hn a,d0_word hn]
  fin_cases a <;> simp [depth,rLast,show ¬n ≤ n-2 by omega]

theorem valid {n:Nat} (hn:3 ≤ n) (s:State n) (hs:s∈core n) : Valid (p0 n hn) (d0 n hn) s := by
  obtain ⟨x,rfl⟩:=(mem_core _).1 hs
  have H:=depth_valid hn x
  unfold Valid partner
  rw [p0_word hn,d0_word hn,d0_word hn,G_eq]
  rcases H with H|H
  · rw [H.1]
    exact Or.inl ⟨word_next (by omega) x,H.2⟩
  · right
    refine ⟨?_,H.2⟩
    calc
      word (next (sigmaMap n hn x)) = F n (word (sigmaMap n hn x)) := word_next (by omega) _
      _ = F n (changeHead (word x) (depth x-(head (word x)+1))) := congrArg (F n) (word_sigma hn x H.1)

def Boundary (n:Nat) (hn:3 ≤ n) : Prop :=
  ∀ S:Finset (State n), core n⊆S  →  (∀ x,F n x∈S ↔ x∈S)  → 
    (∀ x∈core n,p0 n hn x=F n x  →  partner (d0 n hn) x∈S)  → 
    (∀ x∈S,x∉core n  →  ∀ b:Fin 3,changeHead x b∈S)  → 
    ∀ x∈core n,∀ b:Fin 3,changeHead x b∈S

noncomputable def spec (n:Nat) (hn:3 ≤ n) (B:Boundary n hn) : CoreSpec n where
  core:=core n
  p:=p0 n hn
  d:=d0 n hn
  root_mem:=pure_mem hn 0
  stable:=stable hn
  cycle:=cycle hn
  outside:=outside hn
  valid:=valid hn
  pure_mem:=pure_mem hn
  pure_ne:=pure_ne hn
  boundary:=B

end TernaryCore

/-! Module TernaryBoundary -/


namespace TernaryBoundary
open Equiv Equiv.Perm TernaryRegister TernaryDelta TernaryCoreIndex TernaryCoreStep TernaryCore TernaryGreedy BinaryGreedy

def B {n:Nat} (g:Fin 4) (r:Fin (n+1)) (e:Fin 3) : State n := editAt (D n g) r e

theorem delta_boundary {n:Nat} (hn:3 ≤ n) (x:Ix n) (e:Fin 3) :
    delta (changeHead (word x) e)=(R n^x.2.2.val) (B x.1 x.2.2 e) := by
  rw [delta_change (by omega),delta_word hn,B,edit_rotate]

theorem same_delta_cycle {n:Nat} (hn:3 ≤ n) {s t:State n}
    (h:(R n).SameCycle (delta s) (delta t)) : (F n).SameCycle s t := by
  obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
  exact same_of_delta (by omega) hk.symm

theorem delta_cycle_mem {n:Nat} (hn:3 ≤ n) {S:Finset (State n)}
    (hS:∀ x,F n x∈S ↔ x∈S) {s t:State n}
    (h:(R n).SameCycle (delta s) (delta t)) : s∈S ↔ t∈S :=
  same_mem hS (same_delta_cycle hn h)

def Eligible {n:Nat} (hn:3 ≤ n) (u:State n) : Prop :=
  ∃ (x:Ix n) (e:Fin 3), sigmaMap n hn x=x ∧
    depth x=head (changeHead (word x) e)+1 ∧
    changeHead (word x) e∉core n ∧
    (R n).SameCycle u (B x.1 x.2.2 e)

theorem eligible_mem {n:Nat} (hn:3 ≤ n) {S:Finset (State n)}
    (hS:∀ x,F n x∈S ↔ x∈S)
    (rootClosed:∀ x∈core n,p0 n hn x=F n x  →  partner (d0 n hn) x∈S)
    {u:State n} (hu:Eligible hn u) :
    ∀ s,(R n).SameCycle u (delta s)  →  s∈S ∧ s∉core n := by
  obtain ⟨x,e,hx,hd,hout,H⟩:=hu
  let t:=changeHead (word x) e
  have hp : p0 n hn (word x)=F n (word x):=by
    rw [p0_word hn,G_eq,hx,word_next (by omega)]
  have ht:partner (d0 n hn) (word x)=t:=by
    unfold partner t
    rw [d0_word hn,hd,head_change]
    have E:head (word x)+e+1-(head (word x)+1)=e:=by abel
    rw [E]
  have hmem:t∈S:=by rw [←ht]; exact rootClosed (word x) (word_mem x) hp
  have Hd:(R n).SameCycle u (delta t) := by
    rw [delta_boundary hn]
    exact H.pow_right
  intro s hs
  exact ⟨(delta_cycle_mem hn hS (Hd.symm.trans hs)).1 hmem,
    fun h=>hout ((delta_cycle_mem hn (stable hn) (Hd.symm.trans hs)).2 h)⟩

def Certificate {n:Nat} (hn:3 ≤ n) : Prop :=
  ∀ (g:Fin 4) (r:Fin (n+1)) (e:Fin 3), e≠0  → 
    (∃ h:Fin 4,(R n).SameCycle (D n h) (B g r e)) ∨ Eligible hn (B g r e) ∨
      ∃ (t:Fin (n+1)) (b:Fin 3), Eligible hn (editAt (B g r e) t b)

theorem boundary_of_certificate {n:Nat} (hn:3 ≤ n) (C:Certificate hn) : Boundary n hn := by
  intro S hContains hS rootClosed outsideClosed s hs e
  obtain ⟨x,rfl⟩:=(mem_core _).1 hs
  by_cases h0:e=0
  · subst e; rw [change_zero];exact hContains (word_mem _)
  let y:=changeHead (word x) e
  let b:=B x.1 x.2.2 e
  have Hy:(R n).SameCycle b (delta y) := by rw [delta_boundary hn];exact SameCycle.rfl.pow_right
  rcases C x.1 x.2.2 e h0 with H|H|H
  · obtain ⟨g,hg⟩:=H
    let z:State n:=word (g,0,0)
    have hz:delta z=D n g:=by rw [delta_word hn]; simp [z]
    have Hyz:(R n).SameCycle (delta z) (delta y):=by rw [hz];exact hg.trans Hy
    exact (delta_cycle_mem hn hS Hyz).1 (hContains (word_mem _))
  · exact (eligible_mem hn hS rootClosed H y Hy).1
  · obtain ⟨t,b',hB⟩:=H
    have Hr:(R n).SameCycle (delta y) ((R n^t.val) b) := Hy.symm.trans SameCycle.rfl.pow_right
    obtain ⟨k,hk⟩:=Hr.exists_nat_pow_eq
    let y':=(F n^k) y
    have Hdy:delta y'=(R n^t.val) b:=by unfold y';rw [delta_rotate (by omega),hk]
    let z:=changeHead y' b'
    have Hdz:delta z=(R n^t.val) (editAt b t b') := by
      unfold z
      rw [delta_change (by omega),Hdy,edit_rotate]
    have hz:(R n).SameCycle (editAt b t b') (delta z):=by rw [Hdz];exact SameCycle.rfl.pow_right
    obtain ⟨hmem,hout⟩:=eligible_mem hn hS rootClosed hB z hz
    have hBack:changeHead z (-b')=y':=by
      unfold z
      rw [change_twice,add_neg_cancel,change_zero]
    have hm:=outsideClosed z hmem hout (-b')
    rw [hBack] at hm
    exact (same_mem hS (show (F n).SameCycle y y' from SameCycle.rfl.pow_right)).2 hm

end TernaryBoundary

/-! Module TernaryBoundaryAlgebra -/


namespace TernaryBoundaryAlgebra
open Equiv Equiv.Perm TernaryRegister TernaryDelta TernaryCoreIndex
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def B {n:Nat} (g:Fin 4) (r:Fin (n+1)) (e:Fin 3) : State n := editAt (D n g) r e

theorem edit_index {n:Nat} (hn:3 ≤ n) (s:State n) (r i:Fin (n+1)) (e:Fin 3) :
  editAt s r e i = if i.val=r.val then s i-e
    else if i.val=(if r.val=n then 0 else r.val+1) then s i+e else s i := by
  unfold editAt
  simp only [Fin.ext_iff,val_next (by omega:0 < n)]

theorem rot_small {n:Nat} (s:State n) (k:Nat) (hk:k ≤ n) (i:Fin (n+1)):
    (R n^k) s i=s ⟨if i.val+k  <  n+1 then i.val+k else i.val+k-(n+1),by
      have hi:=i.isLt; split <;> omega⟩ := by
  rw [R_index]
  congr 1
  apply Fin.ext
  dsimp
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rename_i h
    rw [show i.val+k=n+1+(i.val+k-(n+1)) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by have hi:=i.isLt;omega)]
    omega

theorem D2to0 {n:Nat} (hn:3 ≤ n) : B (2:Fin 4) (r2 n hn) 1=D n 0 := by
  funext i
  simp [B,edit_index hn,D,r2,show n-2≠n by omega]
  split_ifs <;> first | omega | decide

theorem D3to0 {n:Nat} (hn:3 ≤ n) : B (3:Fin 4) (r2 n hn) 2=D n 0 := by
  funext i
  simp [B,edit_index hn,D,r2,show n-2≠n by omega]
  split_ifs <;> first | omega | decide

theorem D2to1 {n:Nat} (hn:3 ≤ n) : B (2:Fin 4) (r1 n hn) 1=(R n^1) (D n 1) := by
  funext i
  rw [rot_small _ _ (by omega)]
  simp [B,edit_index hn,D,r1,show n-1≠n by omega]
  split_ifs <;> first | omega | decide



def r3 (n:Nat) (hn:3 ≤ n):Fin (n+1):=⟨n-3,by omega⟩

theorem tail_0_zero_2 {n:Nat} (hn:3 ≤ n) : B (0:Fin 4) 0 2=(R n^(n-1)) (D n 3) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ (n-1) (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_0_r2_1 {n:Nat} (hn:3 ≤ n) : B (0:Fin 4) (r2 n hn) 1=(R n^0) (D n 3) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_0_r2_2 {n:Nat} (hn:3 ≤ n) : B (0:Fin 4) (r2 n hn) 2=(R n^0) (D n 2) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_0_r1_1 {n:Nat} (hn:3 ≤ n) : B (0:Fin 4) (r1 n hn) 1=(R n^1) (D n 0) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 1 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_0_r1_2 {n:Nat} (hn:3 ≤ n) : B (0:Fin 4) (r1 n hn) 2=(R n^0) (D n 1) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_0_last_1 {n:Nat} (hn:3 ≤ n) : B (0:Fin 4) (rLast n) 1=(R n^n) (D n 1) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ n (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_0_last_2 {n:Nat} (hn:3 ≤ n) : B (0:Fin 4) (rLast n) 2=(R n^n) (D n 0) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ n (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_1_r1_1 {n:Nat} (hn:3 ≤ n) : B (1:Fin 4) (r1 n hn) 1=(R n^0) (D n 0) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_1_r1_2 {n:Nat} (hn:3 ≤ n) : B (1:Fin 4) (r1 n hn) 2=(R n^1) (D n 0) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 1 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_1_last_2 {n:Nat} (hn:3 ≤ n) : B (1:Fin 4) (rLast n) 2=(R n^n) (D n 2) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ n (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_2_r2_1 {n:Nat} (hn:3 ≤ n) : B (2:Fin 4) (r2 n hn) 1=(R n^0) (D n 0) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_2_r2_2 {n:Nat} (hn:3 ≤ n) : B (2:Fin 4) (r2 n hn) 2=(R n^0) (D n 3) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_2_r1_1 {n:Nat} (hn:3 ≤ n) : B (2:Fin 4) (r1 n hn) 1=(R n^1) (D n 1) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 1 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_2_r1_2 {n:Nat} (hn:3 ≤ n) : (R n^0) (B (2:Fin 4) (r1 n hn) 2)=B (1:Fin 4) (r2 n hn) 2 := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_2_last_1 {n:Nat} (hn:3 ≤ n) : (R n^1) (B (2:Fin 4) (rLast n) 1)=B (1:Fin 4) (r3 n hn) 2 := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 1 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_2_last_2 {n:Nat} (hn:3 ≤ n) : (R n^1) (editAt (B (2:Fin 4) (rLast n) 2) (rLast n) 2)=B (1:Fin 4) (r3 n hn) 2 := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 1 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_3_r2_1 {n:Nat} (hn:3 ≤ n) : B (3:Fin 4) (r2 n hn) 1=(R n^0) (D n 2) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_3_r2_2 {n:Nat} (hn:3 ≤ n) : B (3:Fin 4) (r2 n hn) 2=(R n^0) (D n 0) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 0 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_3_r1_1 {n:Nat} (hn:3 ≤ n) : B (3:Fin 4) (r1 n hn) 1=(R n^2) (D n 0) := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 2 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_3_r1_2 {n:Nat} (hn:3 ≤ n) : (R n^(n-1)) (B (3:Fin 4) (r1 n hn) 2)=B (0:Fin 4) 0 1 := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ (n-1) (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

theorem tail_3_last_1 {n:Nat} (hn:3 ≤ n) : (R n^1) (B (3:Fin 4) (rLast n) 1)=B (1:Fin 4) (r3 n hn) 1 := by
  funext i
  have hi:=i.isLt
  rw [rot_small _ 1 (by omega)]
  simp [B,edit_index hn,D,r3,r2,r1,rLast,
    show n-3≠n by omega,show n-2≠n by omega,show n-1≠n by omega]
  (try split_ifs) <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> first | omega | decide

end TernaryBoundaryAlgebra

/-! Module TernaryBoundaryExclusion -/


namespace TernaryBoundaryExclusion
open Equiv Equiv.Perm TernaryRegister TernaryDelta TernaryCoreIndex
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def CoreDelta {n:Nat} (s:State n) : Prop :=
  ∃ g:Fin 4,(R n).SameCycle (D n g) s

theorem core_eval {n:Nat} {s:State n} (h:CoreDelta s) :
    ∃ (g:Fin 4) (r:Fin (n+1)),∀ i,s i=D n g (i+r) := by
  obtain ⟨g,h⟩:=h
  obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
  refine ⟨g,⟨k % (n+1),Nat.mod_lt _ (by omega)⟩,?_⟩
  intro i
  rw [←hk,R_fin_index]

theorem two_markers {n:Nat} (hn:3 ≤ n) {s:State n} {i j:Fin (n+1)}
    (hi:marker s i) (hj:marker s j) (hne:i≠j) : ¬CoreDelta s := by
  intro H
  obtain ⟨g,r,h⟩:=core_eval H
  have hm:∀ t,marker s t  →  t+r=start n hn g := by
    intro t ht
    apply (marker_D hn g _).1
    unfold marker at *
    rw [←h,show t+r-1=(t-1)+r by abel,←h]
    exact ht
  exact hne (add_right_cancel ((hm i hi).trans (hm j hj).symm))

theorem bad_signature {n:Nat} (hn:3 ≤ n) {s:State n} {i:Fin (n+1)}
    (hi:marker s i) (h1:s i=2) (h2:s (i+1)=2) : ¬CoreDelta s := by
  intro H
  obtain ⟨g,r,h⟩:=core_eval H
  have hm:i+r=start n hn g := by
    apply (marker_D hn g _).1
    unfold marker at *
    rw [←h,show i+r-1=(i-1)+r by abel,←h]
    exact hi
  rw [h,hm,D_start hn] at h1
  rw [h,show i+1+r=i+r+1 by abel,hm,D_next_start hn] at h2
  fin_cases g <;> simp_all

theorem four_positions {n:Nat} (hn:3 ≤ n) {s:State n}
    (a b c d:Fin (n+1))
    (ha:s a≠0) (hb:s b≠0) (hc:s c≠0) (hd:s d≠0)
    (hab:a≠b) (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d) (hcd:c≠d) :
    ¬CoreDelta s := by
  intro H
  obtain ⟨g,r,h⟩:=core_eval H
  have HB:∀ i,s i≠0  →  n-2 ≤ (i+r).val:=by
    intro i hi
    rw [h,D_nonzero hn] at hi
    fin_cases g <;> simp [start,r2,r1,rLast] at hi <;> omega
  have hA:=HB a ha
  have hB:=HB b hb
  have hC:=HB c hc
  have hD:=HB d hd
  have ne:∀ i j:Fin (n+1),i≠j  →  (i+r).val≠(j+r).val:=by
    intro i j hE he
    exact hE (add_right_cancel (Fin.ext he))
  have nAB:=ne a b hab
  have nAC:=ne a c hac
  have nAD:=ne a d had
  have nBC:=ne b c hbc
  have nBD:=ne b d hbd
  have nCD:=ne c d hcd
  have la:=(a+r).isLt
  have lb:=(b+r).isLt
  have lc:=(c+r).isLt
  have ld:=(d+r).isLt
  omega

end TernaryBoundaryExclusion

/-! Module TernaryBoundaryDirect -/


namespace TernaryBoundaryDirect
open Equiv Equiv.Perm TernaryRegister TernaryDelta TernaryCoreIndex TernaryCoreStep TernaryCore TernaryBoundary TernaryBoundaryExclusion
open TernaryBoundaryAlgebra (edit_index r3)
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem eligible_of {n:Nat} (hn:3 ≤ n) (x:Ix n) (e:Fin 3)
    (hx:sigmaMap n hn x=x)
    (hd:depth x=head (word x)+e+1)
    (hout:¬CoreDelta (B x.1 x.2.2 e)) : Eligible hn (B x.1 x.2.2 e) := by
  refine ⟨x,e,hx,by rwa [head_change],?_,SameCycle.rfl⟩
  intro hc
  obtain ⟨y,hy⟩:=(mem_core _).1 hc
  have H:=congrArg delta hy
  rw [delta_word hn,delta_boundary hn] at H
  apply hout
  refine ⟨y.1,?_⟩
  have A:(R n).SameCycle (D n y.1) ((R n^y.2.2.val) (D n y.1)):=SameCycle.rfl.pow_right
  have C:(R n).SameCycle (B x.1 x.2.2 e) ((R n^x.2.2.val) (B x.1 x.2.2 e)):=SameCycle.rfl.pow_right
  rw [H] at A
  exact A.trans C.symm

-- Uniformly evaluate the sparse boundary arrays using only the indices.
theorem out0 {n:Nat} (hn:3 ≤ n) (r:Fin (n+1)) (hr:r.val ≤ n-3) :
    ¬CoreDelta (B 0 r 1) := by
  by_cases hz:r.val=0
  · have E:r=0:=Fin.ext hz
    subst r
    apply bad_signature hn (i:=rLast n)
    · simp [marker,B,edit_index hn,D,rLast,val_prev (by omega:0 < n),show n≠0 by omega,show n≠1 by omega,show n-1≠0 by omega,show n-1≠1 by omega,show n-1≠n by omega,show 0≠n by omega]
    · simp [B,edit_index hn,D,rLast,show n≠0 by omega,show n≠1 by omega,show 0≠n by omega]
    · simp [B,edit_index hn,D,rLast,val_next (by omega:0 < n),show n≠0 by omega,show 0≠n by omega] <;> decide
  · apply two_markers hn (i:=r) (j:=rLast n)
    · simp [marker,B,edit_index hn,D,val_prev (by omega:0 < n),show r.val≠n by omega,show r.val-1≠r.val by omega,show r.val-1≠r.val+1 by omega,show r.val-1≠n by omega,hz]
    · simp [marker,B,edit_index hn,D,rLast,val_prev (by omega:0 < n),show n≠0 by omega,show r.val≠n by omega,show n≠r.val by omega,show n≠r.val+1 by omega,show n-1≠r.val by omega,show n-1≠r.val+1 by omega,show n-1≠n by omega]
    · intro H; have E:=congrArg Fin.val H; simp [rLast] at E; omega

theorem out1 {n:Nat} (hn:3 ≤ n) (r:Fin (n+1)) (hr:r.val ≤ n-2) (e:Fin 3) (he:e≠0):
    ¬CoreDelta (B 1 r e) := by
  by_cases h:r.val=n-2
  · fin_cases e
    · exact False.elim (he rfl)
    · apply bad_signature hn (i:=r)
      · simp [marker,B,edit_index hn,D,val_prev (by omega:0 < n),h,show n-2≠0 by omega,show n-2≠n by omega,show n-2≠n-1 by omega,show n-2-1≠n-2 by omega,show n-2-1≠n-2+1 by omega,show n-2-1≠n-1 by omega,show n-2-1≠n by omega]
      · simp [B,edit_index hn,D,h,show n-2≠n by omega,show n-2≠n-1 by omega] <;> decide
      · simp [B,edit_index hn,D,val_next (by omega:0 < n),h,show n-2≠n by omega,show n-2+1≠n-2 by omega,show n-2+1=n-1 by omega,show n-1≠n-2 by omega]
    · apply two_markers hn (i:=r) (j:=rLast n)
      · simp [marker,B,edit_index hn,D,val_prev (by omega:0 < n),h,show n-2≠0 by omega,show n-2≠n by omega,show n-2≠n-1 by omega,show n-2-1≠n-2 by omega,show n-2-1≠n-2+1 by omega,show n-2-1≠n-1 by omega,show n-2-1≠n by omega]
      · simp [marker,B,edit_index hn,D,rLast,val_prev (by omega:0 < n),h,show n≠0 by omega,show n≠n-2 by omega,show n-2≠n by omega,show n≠n-2+1 by omega,show n-1≠n-2 by omega,show n-1=n-2+1 by omega]
      · intro H;have E:=congrArg Fin.val H;simp [rLast] at E;omega
  · have H:r.val < n-2:=by omega
    apply four_positions hn (a:=r) (b:=r+1) (c:=r1 n hn) (d:=rLast n)
    all_goals try { intro h'; have E:=congrArg Fin.val h'; simp [r1,rLast,val_next (by omega:0 < n),show r.val≠n by omega] at E; omega }
    all_goals fin_cases e <;> simp_all [B,edit_index hn,D,r1,rLast,val_next (by omega:0 < n),show r.val≠n by omega,show r.val≠n-1 by omega,show r.val+1≠r.val by omega,show r.val+1≠n-1 by omega,show r.val+1≠n by omega,show n-1≠r.val by omega,show n-1≠r.val+1 by omega,show n≠r.val by omega,show n≠r.val+1 by omega]
    all_goals (try simp only [Fin.ext_iff,Fin.val_last]) <;> omega

theorem out1last {n:Nat} (hn:3 ≤ n) : ¬CoreDelta (B 1 (rLast n) 1) := by
  apply two_markers hn (i:=0) (j:=r1 n hn)
  all_goals simp [marker,B,edit_index hn,D,r1,rLast,val_prev (by omega:0 < n),show n≠0 by omega,show n-1≠0 by omega,show n-1≠n by omega,show n-1-1≠n by omega,show n-1-1≠n-1 by omega,show n-1-1≠0 by omega,show 0≠n by omega,show 0≠n-1 by omega]
  all_goals (try intro H) <;> (try omega) <;> (try decide)

theorem out3early {n:Nat} (hn:3 ≤ n) (r:Fin (n+1)) (hr:r.val ≤ n-3) :
    ¬CoreDelta (B 3 r 2) := by
  apply four_positions hn (a:=r) (b:=r2 n hn) (c:=r1 n hn) (d:=rLast n)
  all_goals try { intro h'; have E:=congrArg Fin.val h'; simp [r2,r1,rLast] at E; omega }
  all_goals simp [B,edit_index hn,D,r2,r1,rLast,show r.val≠n by omega,show r.val≠n-1 by omega,show r.val≠n-2 by omega,
    show n-2≠r.val by omega,show n-1≠r.val by omega,show n≠r.val by omega,
    show n-1≠r.val+1 by omega,show n≠r.val+1 by omega,show n-2≠n-1 by omega,
    show n-2≠n by omega,show n-1≠n by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem out3last {n:Nat} (hn:3 ≤ n) : ¬CoreDelta (B 3 (rLast n) 2) := by
  by_cases h:n=3
  · subst n
    apply bad_signature hn (i:=0) <;> (try unfold marker) <;> decide
  · apply two_markers hn (i:=0) (j:=r2 n hn)
    all_goals simp [marker,B,edit_index hn,D,r2,rLast,val_prev (by omega:0 < n),show 0≠n by omega,show 0≠n-1 by omega,show 0≠n-2 by omega,show n-2≠0 by omega,show n-2≠n by omega,show n-2≠n-1 by omega,show n-2-1≠n by omega,show n-2-1≠n-2 by omega,show n-2-1≠n-1 by omega,show n-2-1≠0 by omega,show n≠n-1 by omega]
    all_goals (try simp only [Fin.ext_iff,Fin.val_zero]) <;> omega

theorem sigma_early {n:Nat} (hn:3 ≤ n) (g:Fin 4) (q:Fin 3)
  (r:Fin (n+1)) (hr:r.val < n-2) : sigmaMap n hn (g,q,r)=(g,q,r) := by
  have E2:r≠r2 n hn:=by intro h;have E:=congrArg Fin.val h;change r.val=n-2 at E;omega
  have E1:r≠r1 n hn:=by intro h;have E:=congrArg Fin.val h;change r.val=n-1 at E;omega
  have EL:r≠rLast n:=by intro h;have E:=congrArg Fin.val h;change r.val=n at E;omega
  simp [sigmaMap,A0,A1,B0,B1,C0,C1,E2,E1,EL]

theorem direct0 {n:Nat} (hn:3 ≤ n) (r:Fin (n+1)) (hr:r.val ≤ n-3) : Eligible hn (B 0 r 1) := by
  apply eligible_of hn (0,0,r) 1
  · exact sigma_early hn 0 0 r (by omega)
  · simp [depth,word_head,seed,show r.val≠n by omega,show r.val ≤ n-2 by omega]
  · exact out0 hn r hr

theorem direct1 {n:Nat} (hn:3 ≤ n) (r:Fin (n+1)) (hr:r.val ≤ n-2) (e:Fin 3) (he:e≠0) : Eligible hn (B 1 r e) := by
  apply eligible_of hn (1,-e,r) e
  · by_cases h:r=r2 n hn
    · subst r
      rw [TernaryCoreEval.sigma_r2]
      rfl
    · have h':r.val < n-2:=by have H:r.val≠n-2:=fun he=>h (Fin.ext he);omega
      exact sigma_early hn 1 (-e) r h'
  · simp [depth,word_head,seed,show r.val≠n by omega,show r.val≠n-1 by omega]
  · exact out1 hn r hr e he

theorem direct1last {n:Nat} (hn:3 ≤ n) : Eligible hn (B 1 (rLast n) 1) := by
  apply eligible_of hn (1,1,rLast n) 1
  · rw [TernaryCoreEval.sigma_last]
    simp [TernaryCoreEval.sig_last]
  · simp [depth,word_head,seed,rLast]
  · exact out1last hn

theorem direct3early {n:Nat} (hn:3 ≤ n) (r:Fin (n+1)) (hr:r.val ≤ n-3) : Eligible hn (B 3 r 2) := by
  apply eligible_of hn (3,0,r) 2
  · exact sigma_early hn 3 0 r (by omega)
  · simp [depth,word_head,seed,show r.val≠n by omega,show r.val≠n-2 by omega,show r.val ≤ n-2 by omega]
  · exact out3early hn r hr

theorem direct3last {n:Nat} (hn:3 ≤ n) : Eligible hn (B 3 (rLast n) 2) := by
  apply eligible_of hn (3,0,rLast n) 2
  · rw [TernaryCoreEval.sigma_last]
    simp [TernaryCoreEval.sig_last]
  · simp [depth,word_head,seed,rLast,show ¬n ≤ n-2 by omega]
  · exact out3last hn

end TernaryBoundaryDirect

/-! Module TernaryBoundaryTable -/


namespace TernaryBoundaryTable
open Equiv Equiv.Perm TernaryRegister TernaryDelta TernaryCoreIndex TernaryCoreStep TernaryCore TernaryBoundary TernaryBoundaryExclusion TernaryBoundaryDirect
open TernaryBoundaryAlgebra (r3 D2to0 D2to1 D3to0)
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem eligible_cycle {n:Nat} (hn:3 ≤ n) {s t:State n}
    (h:(R n).SameCycle s t) (ht:Eligible hn t) : Eligible hn s := by
  obtain ⟨x,e,hx,hd,ho,H⟩:=ht
  exact ⟨x,e,hx,hd,ho,h.trans H⟩

theorem eligible_pow {n:Nat} (hn:3 ≤ n) (s:State n) (k:Nat)
    (h:Eligible hn ((R n^k) s)) : Eligible hn s :=
  eligible_cycle hn SameCycle.rfl.pow_right h

theorem R_period {n:Nat} (s:State n) : (R n^(n+1)) s=s := by
  funext i
  rw [R_fin_index]
  simp

theorem rot_left_right {n:Nat} (s:State n) : (R n ^ n) ((R n^1) s)=s := by
  rw [←mul_apply,←pow_add,R_period]

theorem bulk2 {n:Nat} (hn:3 ≤ n) (r:Fin (n+1)):
    (R n ^ n) (editAt (B 2 r 2) (r1 n hn) 1)=B 1 (r+1) 2 := by
  unfold B
  rw [edit_comm,show editAt (D n 2) (r1 n hn) 1=(R n^1) (D n 1) from D2to1 hn,
    rotate_edit_any,rot_left_right]
  congr 1
  have E:(⟨n % (n+1),Nat.mod_lt _ (by omega)⟩:Fin (n+1))= -(1:Fin (n+1)) := by
    apply Fin.ext
    change n % (n+1)=(-(1:Fin (n+1))).val
    rw [Nat.mod_eq_of_lt (by omega)]
    have H:=val_prev (by omega:0 < n) (0:Fin (n+1))
    simpa using H.symm
  rw [E,sub_neg_eq_add]

def Case {n:Nat} (hn:3 ≤ n) (g:Fin 4) (r:Fin (n+1)) (e:Fin 3) : Prop :=
    (∃ h:Fin 4,(R n).SameCycle (D n h) (B g r e)) ∨ Eligible hn (B g r e) ∨
      ∃ (t:Fin (n+1)) (b:Fin 3), Eligible hn (editAt (B g r e) t b)

theorem certificate {n:Nat} (hn:3 ≤ n) : Certificate hn := by
  intro g r e he
  have hr:=r.isLt
  have h01 : e=1 ∨ e=2 := by fin_cases e <;> simp_all
  have hrCases:r.val ≤ n-3 ∨ r=r2 n hn ∨ r=r1 n hn ∨ r=rLast n := by
    by_cases h:r.val ≤ n-3
    · exact Or.inl h
    · right
      have h':r.val=n-2 ∨ r.val=n-1 ∨ r.val=n:=by omega
      rcases h' with h'|h'|h'
      · exact Or.inl (Fin.ext h')
      · exact Or.inr (Or.inl (Fin.ext h'))
      · exact Or.inr (Or.inr (Fin.ext h'))
  fin_cases g
  · change Case hn 0 r e
    unfold Case
    rcases hrCases with hrE|hr2|hr1|hrL
    · rcases h01 with he1|he2
      · subst e; exact Or.inr (Or.inl (direct0 hn r hrE))
      · subst e
        by_cases h:r=0
        · subst r; left; refine ⟨3,?_⟩
          rw [show B 0 0 2=(R n^(n-1)) (D n 3) from TernaryBoundaryAlgebra.tail_0_zero_2 hn]
          exact SameCycle.rfl.pow_right
        · right;right;refine ⟨r,2,?_⟩
          unfold B; rw [edit_same]
          exact direct0 hn r hrE
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨3,?_⟩;rw [show B 0 (r2 n hn) 1=(R n^0) (D n 3) from TernaryBoundaryAlgebra.tail_0_r2_1 hn];exact SameCycle.rfl.pow_right
      · left;refine ⟨2,?_⟩;rw [show B 0 (r2 n hn) 2=(R n^0) (D n 2) from TernaryBoundaryAlgebra.tail_0_r2_2 hn];exact SameCycle.rfl.pow_right
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨0,?_⟩;rw [show B 0 (r1 n hn) 1=(R n^1) (D n 0) from TernaryBoundaryAlgebra.tail_0_r1_1 hn];exact SameCycle.rfl.pow_right
      · left;refine ⟨1,?_⟩;rw [show B 0 (r1 n hn) 2=(R n^0) (D n 1) from TernaryBoundaryAlgebra.tail_0_r1_2 hn];exact SameCycle.rfl.pow_right
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨1,?_⟩;rw [show B 0 (rLast n) 1=(R n^n) (D n 1) from TernaryBoundaryAlgebra.tail_0_last_1 hn];exact SameCycle.rfl.pow_right
      · left;refine ⟨0,?_⟩;rw [show B 0 (rLast n) 2=(R n^n) (D n 0) from TernaryBoundaryAlgebra.tail_0_last_2 hn];exact SameCycle.rfl.pow_right
  · change Case hn 1 r e
    unfold Case
    rcases hrCases with hrE|hr2|hr1|hrL
    · exact Or.inr (Or.inl (direct1 hn r (by omega) e he))
    · subst r;exact Or.inr (Or.inl (direct1 hn _ le_rfl e he))
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨0,?_⟩;rw [show B 1 (r1 n hn) 1=(R n^0) (D n 0) from TernaryBoundaryAlgebra.tail_1_r1_1 hn];exact SameCycle.rfl.pow_right
      · left;refine ⟨0,?_⟩;rw [show B 1 (r1 n hn) 2=(R n^1) (D n 0) from TernaryBoundaryAlgebra.tail_1_r1_2 hn];exact SameCycle.rfl.pow_right
    · subst r;rcases h01 with h|h <;> subst e
      · exact Or.inr (Or.inl (direct1last hn))
      · left;refine ⟨2,?_⟩;rw [show B 1 (rLast n) 2=(R n^n) (D n 2) from TernaryBoundaryAlgebra.tail_1_last_2 hn];exact SameCycle.rfl.pow_right
  · change Case hn 2 r e
    unfold Case
    rcases hrCases with hrE|hr2|hr1|hrL
    · rcases h01 with h|h <;> subst e
      · right;right;refine ⟨r2 n hn,1,?_⟩
        unfold B;rw [edit_comm,show editAt (D n 2) (r2 n hn) 1=D n 0 from D2to0 hn]
        exact direct0 hn r hrE
      · right;right;refine ⟨r1 n hn,1,?_⟩
        apply eligible_pow hn _ n
        rw [bulk2 hn]
        exact direct1 hn (r+1) (by rw [val_next (by omega)]; split <;> omega) 2 (by decide)
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨0,?_⟩;rw [show B 2 (r2 n hn) 1=(R n^0) (D n 0) from TernaryBoundaryAlgebra.tail_2_r2_1 hn];exact SameCycle.rfl.pow_right
      · left;refine ⟨3,?_⟩;rw [show B 2 (r2 n hn) 2=(R n^0) (D n 3) from TernaryBoundaryAlgebra.tail_2_r2_2 hn];exact SameCycle.rfl.pow_right
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨1,?_⟩;rw [show B 2 (r1 n hn) 1=(R n^1) (D n 1) from TernaryBoundaryAlgebra.tail_2_r1_1 hn];exact SameCycle.rfl.pow_right
      · right;left;apply eligible_pow hn _ 0
        rw [show (R n^0) (B 2 (r1 n hn) 2)=B 1 (r2 n hn) 2 from TernaryBoundaryAlgebra.tail_2_r1_2 hn]
        exact direct1 hn _ le_rfl 2 (by decide)
    · subst r;rcases h01 with h|h <;> subst e
      · right;left;apply eligible_pow hn _ 1
        rw [show (R n^1) (B 2 (rLast n) 1)=B 1 (r3 n hn) 2 from TernaryBoundaryAlgebra.tail_2_last_1 hn]
        exact direct1 hn _ (by change n-3 ≤ n-2;omega) 2 (by decide)
      · right;right;refine ⟨rLast n,2,?_⟩;apply eligible_pow hn _ 1
        rw [show (R n^1) (editAt (B 2 (rLast n) 2) (rLast n) 2)=B 1 (r3 n hn) 2 from TernaryBoundaryAlgebra.tail_2_last_2 hn]
        exact direct1 hn _ (by change n-3 ≤ n-2;omega) 2 (by decide)
  · change Case hn 3 r e
    unfold Case
    rcases hrCases with hrE|hr2|hr1|hrL
    · rcases h01 with h|h <;> subst e
      · right;right;refine ⟨r2 n hn,2,?_⟩
        unfold B;rw [edit_comm,show editAt (D n 3) (r2 n hn) 2=D n 0 from D3to0 hn]
        exact direct0 hn r hrE
      · exact Or.inr (Or.inl (direct3early hn r hrE))
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨2,?_⟩;rw [show B 3 (r2 n hn) 1=(R n^0) (D n 2) from TernaryBoundaryAlgebra.tail_3_r2_1 hn];exact SameCycle.rfl.pow_right
      · left;refine ⟨0,?_⟩;rw [show B 3 (r2 n hn) 2=(R n^0) (D n 0) from TernaryBoundaryAlgebra.tail_3_r2_2 hn];exact SameCycle.rfl.pow_right
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨0,?_⟩;rw [show B 3 (r1 n hn) 1=(R n^2) (D n 0) from TernaryBoundaryAlgebra.tail_3_r1_1 hn];exact SameCycle.rfl.pow_right
      · right;left;apply eligible_pow hn _ (n-1)
        rw [show (R n^(n-1)) (B 3 (r1 n hn) 2)=B 0 0 1 from TernaryBoundaryAlgebra.tail_3_r1_2 hn]
        exact direct0 hn 0 (by simp)
    · subst r;rcases h01 with h|h <;> subst e
      · right;left;apply eligible_pow hn _ 1
        rw [show (R n^1) (B 3 (rLast n) 1)=B 1 (r3 n hn) 1 from TernaryBoundaryAlgebra.tail_3_last_1 hn]
        exact direct1 hn _ (by change n-3 ≤ n-2;omega) 1 (by decide)
      · exact Or.inr (Or.inl (direct3last hn))

end TernaryBoundaryTable

/-! Module TernarySmall -/


namespace TernarySmall
open N2Block SmallWords

def arr3 : List (Fin 3) := [0,0,0,1,2,2,1,0,1,0,2,0,2,1,2,1,1,0,0,2,2,2,0,1,1,1,2]
def w3 (i:Nat):Fin 3:=arr3.getD (i % 27) 0
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem inj : ∀ i j:Fin 27, (w3 i.val=w3 j.val)  →  (w3 (i.val+1)=w3 (j.val+1))  → 
    (w3 (i.val+2)=w3 (j.val+2))  →  i=j := by decide

theorem occ_check : ∀ s:Fin 27,∀ L:Fin 28,∀ a b:Fin 3,
    occ w3 a s.val L.val ≤ occ w3 b s.val L.val+3 := by decide

theorem mod_eq (i j:Nat) (h:i % 27=j % 27) : w3 i=w3 j := by simp [w3,h]

theorem three : IsDeBruijn 3 3 w3 ∧ ∀ s L (a b:Fin 3), L ≤ 3^3  →  occ w3 a s L ≤ occ w3 b s L+3 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    exact mod_eq _ _ (Nat.add_mod_right i 27)
  · intro i j hi hj H
    exact congrArg Fin.val (inj ⟨i,hi⟩ ⟨j,hj⟩ (H 0 (by decide)) (H 1 (by decide)) (H 2 (by decide)))
  · intro s L a b hL
    rw [occ_start_mod w3 mod_eq a s L,occ_start_mod w3 mod_eq b s L]
    exact occ_check ⟨s % 27,Nat.mod_lt _ (by decide)⟩ ⟨L,by omega⟩ a b
end TernarySmall

/-! Module TernaryComplete -/


namespace TernaryComplete
open N2Block
theorem H3 : ∀ n:Nat,3  ≤  n  → 
  ∃ w:Nat → Fin 3, IsDeBruijn n 3 w ∧ ∀ s L (a b:Fin 3), L ≤ 3^n  →  occ w a s L ≤ occ w b s L+n := by
  intro n hn
  by_cases h:n=3
  · subst n
    exact ⟨TernarySmall.w3,TernarySmall.three⟩
  · have H:3 ≤ n-1:=by omega
    have E:=TernaryFinal.theorem_of_core (TernaryCore.spec (n-1) H
      (TernaryBoundary.boundary_of_certificate H (TernaryBoundaryTable.certificate H)))
    rw [show n-1+1=n by omega] at E
    obtain ⟨w,hw,hb⟩:=E
    refine ⟨w,hw,?_⟩
    intro s L a b hL
    have J:=hb s L a b hL
    omega
end TernaryComplete

#print axioms TernaryComplete.H3

theorem OMA.solution : OMA.R_de_bruijn_minimum_discrepancy_R1.H3 := TernaryComplete.H3
#print axioms OMA.solution
