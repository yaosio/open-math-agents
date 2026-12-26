import Mathlib
namespace OMA.S_de_bruijn_minimum_discrepancy
def occ {k : Nat} (w : Nat → Fin k) (a : Fin k) (s L : Nat) : Nat :=
  ((List.range L).filter fun i => w (s + i) = a).length
def IsDeBruijn (n k : Nat) (w : Nat → Fin k) : Prop :=
  (∀ i, w (i + k ^ n) = w i) ∧
    ∀ i j, i < k ^ n → j < k ^ n → (∀ t < n, w (i + t) = w (j + t)) → i = j
end OMA.S_de_bruijn_minimum_discrepancy
namespace OMA.R_de_bruijn_minimum_discrepancy_R1
def H1 : Prop := ∀ n : Nat, 2 ≤ n →
  ∃ w : Nat → Fin 2, OMA.S_de_bruijn_minimum_discrepancy.IsDeBruijn n 2 w ∧
    ∀ s L (a b : Fin 2), L ≤ 2 ^ n →
      OMA.S_de_bruijn_minimum_discrepancy.occ w a s L ≤
        OMA.S_de_bruijn_minimum_discrepancy.occ w b s L + n
end OMA.R_de_bruijn_minimum_discrepancy_R1

set_option linter.unusedSimpArgs false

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

/-! Module BinaryRegister -/


namespace BinaryRegister
open Equiv Equiv.Perm BinaryGreedy
abbrev State (n:Nat) := Fin (n+1)  →  Bool

def head {n:Nat} (s:State n) : Bool := s 0
def append {n:Nat} (s:State n) (b:Bool) : State n :=
  Fin.snoc (fun i:Fin n=>s i.succ) b

def F (n:Nat) : Perm (State n) where
  toFun s:=append s (!(head s))
  invFun s:=Fin.cons (!(s (Fin.last n))) (fun i:Fin n=>s i.castSucc)
  left_inv s:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [append,head]
    · simp [append]
  right_inv s:=by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp [append,head]
    · simp [append]

def T (n:Nat) : Perm (State n) where
  toFun s:=Fin.cons (!(head s)) (fun i:Fin n=>s i.succ)
  invFun s:=Fin.cons (!(head s)) (fun i:Fin n=>s i.succ)
  left_inv s:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i <;> simp [head]
  right_inv s:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i <;> simp [head]

def C {n:Nat} (s:State n) : State n := fun i=>!(s i)
def wt {n:Nat} (s:State n) : Int := ∑ i, if s i then (1:Int) else 0

@[simp] theorem F_apply {n:Nat} (s:State n) : F n s=append s (!(head s)) := rfl
@[simp] theorem T_zero {n:Nat} (s:State n) : T n s 0=!(s 0) := by simp [T,head]
theorem T_twice {n:Nat} (s:State n) : T n (T n s)=s := (T n).left_inv _
theorem T_ne {n:Nat} (s:State n) : T n s≠s := by
  intro H
  have h := congrFun H 0
  rw [T_zero] at h
  cases h' : s 0 <;> simp_all

theorem C_comm {n:Nat} (s:State n) : T n (C s)=C (T n s) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [T,C,head]

theorem wt_append {n:Nat} (s:State n) (b:Bool) :
    wt (append s b)=wt s-(if head s then 1 else 0)+(if b then 1 else 0) := by
  unfold head wt
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  simp only [append,Fin.snoc_castSucc,Fin.snoc_last]
  rw [add_comm (if s 0=true then (1:Int) else 0) _,add_sub_cancel_right]

theorem wt_T {n:Nat} (s:State n) :
    wt (T n s)=wt s+(if head s then -1 else 1) := by
  unfold wt
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [T,head]
  by_cases h:s 0=true
  · simp [h]
  · have hf:s 0=false:=Bool.eq_false_iff.mpr h
    simp [hf,add_comm]

theorem inc {n:Nat} (s:State n) :
    wt (F n s)=wt s+(if head s then -1 else 1) := by
  rw [F_apply,wt_append]
  cases h:head s <;> simp [h] <;> omega

theorem flat {n:Nat} (s:State n) : wt (F n (T n s))=wt s := by
  rw [inc,wt_T]
  change wt s+(if head s then -1 else 1)+(if T n s 0 then -1 else 1)=wt s
  rw [T_zero]
  cases h:s 0 <;> simp [h,head] <;> omega

theorem weight_bound {n:Nat} (s:State n) : 0 ≤ wt s ∧ wt s ≤ n+1 := by
  unfold wt
  refine ⟨Finset.sum_nonneg (fun i _=>by split <;> omega),?_⟩
  calc
    _  ≤  ∑ _i:Fin (n+1), (1:Int) := Finset.sum_le_sum (fun i _=>by split <;> omega)
    _ = _ := by simp

theorem top_ones {n:Nat} (s:State n) (h:wt s=n+1) : ∀ i,s i=true := by
  intro i
  by_contra! hno
  have hfalse:s i=false:=Bool.eq_false_iff.mpr hno
  have Hcard : ((Finset.univ.filter (fun j:Fin (n+1)=>s j=true)).card:Int)=n+1 := by simpa [wt] using h
  have Hsub : (Finset.univ.filter (fun j:Fin (n+1)=>s j=true))⊆Finset.univ.erase i := by
    intro j hj
    simp at hj
    exact Finset.mem_erase.mpr ⟨fun he=>by subst j; simp [hfalse] at hj,Finset.mem_univ _⟩
  have Hle:=Finset.card_le_card Hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)] at Hle
  simp at Hle
  omega

theorem append_index {n:Nat} (s:State n) (b:Bool) (i:Fin (n+1)) :
    append s b i=if h:i.val < n then s ⟨i.val+1,by omega⟩ else b := by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [append]
  · simp [append,j.isLt]
    rfl

theorem pow_index {n:Nat} (s:State n) (t:Nat) (ht:t ≤ n+1) (i:Fin (n+1)) :
    (F n ^ t) s i =
      if h:i.val+t < n+1 then s ⟨i.val+t,h⟩ else !(s ⟨i.val+t-(n+1),by have hi:=i.isLt;omega⟩) := by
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
        congr 1
        apply Fin.ext
        simp
        omega
      · rw [dif_neg (by omega : ¬i.val+1+t < n+1),dif_neg H]
        congr 2
        apply Fin.ext
        simp
        omega
    · rename_i h
      have hi:i.val=n:=by have H:=i.isLt; omega
      simp only [head]
      rw [ih (by omega)]
      simp [show t < n+1 by omega,show ¬i.val+(t+1) < n+1 by omega]
      congr 2
      omega

theorem pow_complement {n:Nat} (s:State n) : (F n^(n+1)) s=C s := by
  funext i
  rw [pow_index s (n+1) (by omega)]
  simp [C,show ¬i.val+(n+1) < n+1 by omega]

def root (n:Nat) : State n := fun _=>false

def window {n:Nat} (s:State n) (t:Nat) (ht:t ≤ n+1) : State n :=
  fun i=>if h:i.val+t < n+1 then false else s ⟨i.val+t-(n+1),by have hi:=i.isLt; omega⟩

theorem window_zero {n:Nat} (s:State n) : window s 0 (by omega)=root n := by
  funext i
  simp [window,root,i.isLt]

theorem window_full {n:Nat} (s:State n) : window s (n+1) (by omega)=s := by
  funext i
  unfold window
  rw [dif_neg (by omega)]
  congr 1
  apply Fin.ext
  simp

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
      congr 1
      apply Fin.ext
      simp
      omega
  · rename_i h
    have hi:i.val=n:=by have H:=i.isLt;omega
    simp only [window]
    rw [dif_neg (by omega)]
    congr 1
    apply Fin.ext
    simp
    omega

theorem append_choice {n:Nat} (s:State n) (b:Bool) :
    append s b=F n s ∨ append s b=F n (T n s) := by
  cases h:head s <;> cases b <;> change s 0=_ at h
  · right
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,head,T,h]
  · left; simp [head,h]
  · left; simp [head,h]
  · right
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,head,T,h]

theorem connected (n:Nat) (S:Finset (State n)) (hr:root n∈S)
    (hF:∀ a,F n a∈S ↔ a∈S) (hT:∀ a∈S,T n a∈S) : S=Finset.univ := by
  classical
  ext s
  simp only [Finset.mem_univ,iff_true]
  have H : ∀ t:Nat, ∀ ht:t ≤ n+1,window s t ht∈S := by
    intro t
    induction t with
    | zero => intro ht; rw [window_zero]; exact hr
    | succ t ih =>
      intro ht
      rw [←window_step s t (by omega)]
      rcases append_choice (window s t (by omega)) (s ⟨t,by omega⟩) with H|H
      · rw [H]; exact (hF _).2 (ih (by omega))
      · rw [H]; exact (hF _).2 (hT _ (ih (by omega)))
  have H' := H (n+1) (by omega)
  rwa [window_full] at H'

noncomputable def data (n:Nat) : Data (State n) where
  F:=F n
  T:=T n
  C:=C
  root:=root n
  h:=head
  w:=wt
  n:=n+1
  Tinvolution:=T_twice
  Tne:=T_ne
  Ccycle:=fun s=>by rw [←pow_complement]; exact SameCycle.rfl.pow_right
  Ccomm:=C_comm
  Cbit:=fun _=>rfl
  Tbit:=fun s=>T_zero s
  inc:=inc
  flat:=flat
  weight_bound:=weight_bound
  top_root:=by
    intro s hs
    have H:s=C (root n):=by funext i; exact top_ones s hs i
    rw [H,←pow_complement]; exact SameCycle.rfl.pow_right
  connected:=connected n

end BinaryRegister

/-! Module BinaryFinal -/


namespace BinaryFinal
open Equiv Equiv.Perm BinaryRegister BinaryGreedy N2Block

theorem shift {n:Nat} {p:Perm (State n)} {d:State n → Bool}
    (I:Inv (data n) Finset.univ p d) (s:State n) (i:Fin n) :
    p s i.castSucc=s i.succ := by
  rcases I.arc s with H|H
  · change p s=F n s at H
    rw [H]; simp [append]
  · change p s=F n (T n s) at H
    rw [H]; simp [append,T]

theorem iter_shift {n:Nat} {p:Perm (State n)} {d:State n → Bool}
    (I:Inv (data n) Finset.univ p d) (s:State n) (t:Nat) (i:Fin (n+1))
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
      _ = s ⟨i.val+(t+1),hi⟩ := by
        apply congrArg s
        apply Fin.ext
        simp [j]
        omega

def bit (b:Bool) : Fin 2 := if b then 1 else 0

theorem bit_inj : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp [bit] at h ⊢

noncomputable def word {n:Nat} (p:Perm (State n)) (i:Nat) : Fin 2 :=
  bit (((p^i) (root n)) 0)

theorem word_at {n:Nat} {p:Perm (State n)} {d:State n → Bool} (I:Inv (data n) Finset.univ p d)
    (s:Nat) (t:Fin (n+1)) : word p (s+t.val)=bit (((p^s) (root n)) t) := by
  unfold word
  rw [Nat.add_comm,pow_add,mul_apply,iter_shift I _ t.val 0 (by simpa using t.isLt)]
  apply congrArg bit
  apply congrArg ((p^s) (root n))
  apply Fin.ext
  simp

theorem card_state (n:Nat) : Fintype.card (State n)=2^(n+1) := by simp [State,Fintype.card_fun]

theorem debruijn {n:Nat} {p:Perm (State n)} {d:State n → Bool} (I:Inv (data n) Finset.univ p d) :
    IsDeBruijn (n+1) 2 (word p) := by
  have hc:(Finset.univ : Finset (State n)).card=2^(n+1) := by simp [card_state]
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
      exact bit_inj h
    have M: i ≡ j [MOD (Finset.univ : Finset (State n)).card] := (I.cycle.pow_apply_eq_pow_apply hm).1 E
    rw [hc] at M
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using M

theorem occ_diff {n:Nat} {p:Perm (State n)} {d:State n → Bool} (I:Inv (data n) Finset.univ p d)
    (s L:Nat) : (occ (word p) 0 s L:Int)-(occ (word p) 1 s L:Int)=
      pot (data n) d ((p^(s+L)) (root n))-pot (data n) d ((p^s) (root n)) := by
  induction L with
  | zero => simp [occ_zero]
  | succ L ih =>
    rw [occ_succ,occ_succ,show s+(L+1)=(s+L)+1 by omega,pow_succ',mul_apply,I.increment]
    change (↑(occ (word p) 0 s L + if word p (s+L)=0 then 1 else 0):Int) -
        ↑(occ (word p) 1 s L + if word p (s+L)=1 then 1 else 0) =
      pot (data n) d ((p^(s+L)) (root n)) + (if ((p^(s+L)) (root n)) 0 then -1 else 1)
        - pot (data n) d ((p^s) (root n))
    by_cases h:((p^(s+L)) (root n)) 0=true
    · simp [word,bit,h]; omega
    · have hf:((p^(s+L)) (root n)) 0=false:=Bool.eq_false_iff.mpr h
      simp [word,bit,hf]; omega

theorem bound {n:Nat} {p:Perm (State n)} {d:State n → Bool} (I:Inv (data n) Finset.univ p d)
    (s L:Nat) (a b:Fin 2) : occ (word p) a s L ≤ occ (word p) b s L+n+1 := by
  have H:=occ_diff I s L
  have H1:=potential_bound I ((p^(s+L)) (root n))
  have H2:=potential_bound I ((p^s) (root n))
  change 0 ≤ pot (data n) d ((p^(s+L)) (root n)) ∧ pot (data n) d ((p^(s+L)) (root n)) ≤  (n+1:Nat) at H1
  change 0 ≤ pot (data n) d ((p^s) (root n)) ∧ pot (data n) d ((p^s) (root n)) ≤  (n+1:Nat) at H2
  have hc (x:Fin 2):x=0∨x=1 := by
    by_cases h:x.val=0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by have hx:=x.isLt;omega))
  rcases hc a with rfl|rfl <;> rcases hc b with rfl|rfl <;> omega

theorem H1 : ∀ n:Nat, 2 ≤ n  → 
    ∃ w:Nat → Fin 2, IsDeBruijn n 2 w ∧
      ∀ s L (a b:Fin 2), L ≤ 2^n  →  occ w a s L ≤ occ w b s L+n := by
  intro N hN
  obtain ⟨n,rfl⟩:∃ n,N=n+1 := ⟨N-1,by omega⟩
  obtain ⟨p,d,I⟩:=BinaryGreedy.all (data n)
  refine ⟨word p,debruijn I,?_⟩
  intro s L a b _
  simpa [Nat.add_assoc] using bound I s L a b

end BinaryFinal

#print axioms BinaryFinal.H1

 theorem OMA.solution : OMA.R_de_bruijn_minimum_discrepancy_R1.H1 := BinaryFinal.H1
#print axioms OMA.solution
