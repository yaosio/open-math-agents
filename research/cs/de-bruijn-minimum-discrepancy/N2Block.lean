import Lean

/-! General block-balance theorem: aligned permutation blocks imply
discrepancy at most two on every interval, of any length. -/
namespace N2Block

def occ {A : Type} [DecidableEq A] (w : Nat → A) (a : A) (s L : Nat) : Nat :=
  ((List.range L).filter fun i => w (s+i) = a).length

theorem occ_succ {A : Type} [DecidableEq A] (w : Nat → A) (a : A) (s L : Nat) :
    occ w a s (L+1) = occ w a s L + (if w (s+L) = a then 1 else 0) := by
  unfold occ
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : w (s+L) = a <;> simp [h]

theorem occ_zero {A : Type} [DecidableEq A] (w : Nat → A) (a : A) (s : Nat) :
    occ w a s 0 = 0 := rfl

theorem occ_add {A : Type} [DecidableEq A] (w : Nat → A) (a : A) (s l m : Nat) :
    occ w a s (l+m) = occ w a s l + occ w a (s+l) m := by
  induction m with
  | zero => simp [occ_zero]
  | succ m ih =>
    rw [Nat.add_succ, occ_succ, occ_succ, ih]
    rw [Nat.add_assoc s l m, Nat.add_assoc]

theorem occ_mono {A : Type} [DecidableEq A] (w : Nat → A) (a : A) (s l m : Nat)
    (h : l ≤ m) : occ w a s l ≤ occ w a s m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [occ_add]
  omega

theorem aligned_prefix {A : Type} [DecidableEq A] (w : Nat → A) (a : A) (k : Nat)
    (h : ∀ j, occ w a (j*k) k = 1) (j : Nat) :
    occ w a 0 (j*k) = j := by
  induction j with
  | zero => simp [occ_zero]
  | succ j ih =>
    rw [Nat.succ_mul, occ_add, ih, Nat.zero_add, h j]

theorem prefix_between {A : Type} [DecidableEq A] (w : Nat → A) (a : A) (k : Nat)
    (hk : 0 < k)
    (h : ∀ j, occ w a (j*k) k = 1) (s : Nat) :
    s/k ≤ occ w a 0 s ∧ occ w a 0 s ≤ s/k + 1 := by
  have he : s = (s/k)*k + s%k := by
    have hdiv := Nat.div_add_mod s k
    rw [Nat.mul_comm] at hdiv
    omega
  have hr : s%k < k := Nat.mod_lt s hk
  have h1 : (s/k)*k ≤ s := by omega
  have h2 : s ≤ (s/k+1)*k := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h3 := occ_mono w a 0 ((s/k)*k) s h1
  have h4 := occ_mono w a 0 s ((s/k+1)*k) h2
  rw [aligned_prefix w a k h (s/k)] at h3
  rw [aligned_prefix w a k h (s/k+1)] at h4
  exact ⟨h3,h4⟩

theorem balanced_blocks {A : Type} [DecidableEq A] (w : Nat → A) (k : Nat)
    (hk : 0 < k)
    (h : ∀ a j, occ w a (j*k) k = 1) :
    ∀ s L a b, occ w a s L ≤ occ w b s L + 2 := by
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
def IsDeBruijn (n k : Nat) (w : Nat → Fin k) : Prop :=
  (∀ i, w (i + k ^ n) = w i) ∧
    ∀ i j, i < k ^ n → j < k ^ n → (∀ t < n, w (i + t) = w (j + t)) → i = j

theorem row_window_injective (k : Nat) (w : Nat → Fin k)
    (hk : 0 < k)
    (periodic : ∀ i, w (i+k^2) = w i)
    (insideNe : ∀ q r, q < k → r+1 < k →
      w (q*k+r) ≠ w (q*k+r+1))
    (insideInj : ∀ q r q' r', q < k → q' < k →
      r+1 < k → r'+1 < k →
      w (q*k+r) = w (q'*k+r') →
      w (q*k+r+1) = w (q'*k+r'+1) → q=q' ∧ r=r')
    (endEq : ∀ q, q < k →
      w (q*k+(k-1)) = w (q*k+(k-1)+1))
    (endInj : ∀ q q', q < k → q' < k →
      w (q*k+(k-1)) = w (q'*k+(k-1)) → q=q') :
    IsDeBruijn 2 k w := by
  refine ⟨periodic, ?_⟩
  intro i j hi hj H
  have hiq : i/k < k := by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    simpa [Nat.pow_succ] using hi
  have hjq : j/k < k := by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    simpa [Nat.pow_succ] using hj
  have hir := Nat.mod_lt i hk
  have hjr := Nat.mod_lt j hk
  have hii : i/k*k + i%k = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i k
  have hjj : j/k*k + j%k = j := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod j k
  have h0 := H 0 (by decide)
  have h1 := H 1 (by decide)
  simp only [Nat.add_zero] at h0
  have E0 : w (i/k*k+i%k) = w (j/k*k+j%k) := by simpa only [hii,hjj] using h0
  have E1 : w (i/k*k+i%k+1) = w (j/k*k+j%k+1) := by simpa only [hii,hjj] using h1
  by_cases hri : i%k+1 < k
  · by_cases hrj : j%k+1 < k
    · obtain ⟨a,b⟩ := insideInj (i/k) (i%k) (j/k) (j%k) hiq hjq hri hrj E0 E1
      rw [a,b] at hii
      omega
    · have HJ : j%k = k-1 := by omega
      have hn := insideNe (i/k) (i%k) hiq hri
      have he := endEq (j/k) hjq
      rw [HJ] at E0 E1
      exact False.elim (hn (E0.trans (he.trans E1.symm)))
  · have HI : i%k = k-1 := by omega
    by_cases hrj : j%k+1 < k
    · have hn := insideNe (j/k) (j%k) hjq hrj
      have he := endEq (i/k) hiq
      rw [HI] at E0 E1
      exact False.elim (hn (E0.symm.trans (he.trans E1)))
    · have HJ : j%k = k-1 := by omega
      rw [HI,HJ] at E0
      have he := endInj (i/k) (j/k) hiq hjq E0
      rw [he,HI] at hii
      rw [HJ] at hjj
      omega

theorem order_two_from_aligned_rows (k : Nat) (w : Nat → Fin k)
    (hk : 0 < k)
    (periodic : ∀ i, w (i+k^2) = w i)
    (insideNe : ∀ q r, q < k → r+1 < k →
      w (q*k+r) ≠ w (q*k+r+1))
    (insideInj : ∀ q r q' r', q < k → q' < k →
      r+1 < k → r'+1 < k →
      w (q*k+r) = w (q'*k+r') →
      w (q*k+r+1) = w (q'*k+r'+1) → q=q' ∧ r=r')
    (endEq : ∀ q, q < k →
      w (q*k+(k-1)) = w (q*k+(k-1)+1))
    (endInj : ∀ q q', q < k → q' < k →
      w (q*k+(k-1)) = w (q'*k+(k-1)) → q=q')
    (block : ∀ a j, occ w a (j*k) k = 1) :
    IsDeBruijn 2 k w ∧ ∀ s L (a b : Fin k), L ≤ k^2 →
      occ w a s L ≤ occ w b s L + 2 := by
  refine ⟨row_window_injective k w hk periodic insideNe insideInj endEq endInj, ?_⟩
  intro s L a b _
  exact balanced_blocks w k hk block s L a b


def wordOfRows {k : Nat} (R : Nat → Nat → Fin k) (i : Nat) : Fin k :=
  R ((i/k)%k) (i%k)

theorem wordOfRows_eval {k : Nat} (hk : 0 < k) (R : Nat → Nat → Fin k)
    (q r : Nat) (hr : r < k) :
    wordOfRows R (q*k+r) = R (q%k) r := by
  unfold wordOfRows
  rw [Nat.mul_comm q k, Nat.mul_add_div hk, Nat.mul_add_mod, Nat.div_eq_of_lt hr,
    Nat.mod_eq_of_lt hr, Nat.add_zero]

theorem wordOfRows_periodic {k : Nat} (hk : 0 < k) (R : Nat → Nat → Fin k) (i : Nat) :
    wordOfRows R (i+k^2) = wordOfRows R i := by
  unfold wordOfRows
  rw [show k^2 = k*k by simp [Nat.pow_succ], Nat.add_mul_div_right i k hk,
    Nat.add_mul_mod_self_right, Nat.add_mod_right]

theorem singleton_filter_of_unique {A : Type} [DecidableEq A]
    (l : List A) (r : A) (nd : l.Nodup) (hr : r ∈ l)
    (hu : ∀ x, x ∈ l → x = r) : l.length = 1 := by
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

theorem block_of_rows {k : Nat} (hk : 0 < k) (R : Nat → Nat → Fin k)
    (hrow : ∀ q, q < k → ∀ a : Fin k, ∃ r, r < k ∧ R q r = a ∧
      ∀ s, s < k → R q s = a → s = r) :
    ∀ a j, occ (wordOfRows R) a (j*k) k = 1 := by
  intro a j
  obtain ⟨r,hr,he,hu⟩ := hrow (j%k) (Nat.mod_lt j hk) a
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

theorem order_two_from_cyclic_rows (k : Nat) (hk : 0 < k) (R : Nat → Nat → Fin k)
    (hrow : ∀ q, q < k → ∀ a : Fin k, ∃ r, r < k ∧ R q r = a ∧
      ∀ s, s < k → R q s = a → s = r)
    (hne : ∀ q r, q < k → r+1 < k → R q r ≠ R q (r+1))
    (hinj : ∀ q r q' r', q < k → q' < k → r+1 < k → r'+1 < k →
      R q r = R q' r' → R q (r+1) = R q' (r'+1) → q=q' ∧ r=r')
    (hjoin : ∀ q, q < k → R q (k-1) = R ((q+1)%k) 0)
    (hend : ∀ q q', q < k → q' < k → R q (k-1) = R q' (k-1) → q=q') :
    ∃ w : Nat → Fin k, IsDeBruijn 2 k w ∧ ∀ s L (a b : Fin k), L ≤ k^2 →
      occ w a s L ≤ occ w b s L + 2 := by
  refine ⟨wordOfRows R, order_two_from_aligned_rows k (wordOfRows R) hk
    (wordOfRows_periodic hk R) ?_ ?_ ?_ ?_ (block_of_rows hk R hrow)⟩
  · intro q r hq hr
    have hr0 : r < k := by omega
    rw [wordOfRows_eval hk R q r hr0, Nat.mod_eq_of_lt hq,
      Nat.add_assoc, wordOfRows_eval hk R q (r+1) hr, Nat.mod_eq_of_lt hq]
    exact hne q r hq hr
  · intro q r q' r' hq hq' hr hr' h0 h1
    have hr0 : r < k := by omega
    have hr0' : r' < k := by omega
    rw [wordOfRows_eval hk R q r hr0, wordOfRows_eval hk R q' r' hr0',
      Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at h0
    rw [Nat.add_assoc, Nat.add_assoc, wordOfRows_eval hk R q (r+1) hr,
      wordOfRows_eval hk R q' (r'+1) hr', Nat.mod_eq_of_lt hq,
      Nat.mod_eq_of_lt hq'] at h1
    exact hinj q r q' r' hq hq' hr hr' h0 h1
  · intro q hq
    have hr : k-1 < k := by omega
    rw [wordOfRows_eval hk R q (k-1) hr, Nat.mod_eq_of_lt hq]
    have H : q*k+(k-1)+1 = (q+1)*k+0 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_zero]; omega
    rw [H, wordOfRows_eval hk R (q+1) 0 hk]
    exact hjoin q hq
  · intro q q' hq hq' H
    have hr : k-1 < k := by omega
    rw [wordOfRows_eval hk R q (k-1) hr, wordOfRows_eval hk R q' (k-1) hr,
      Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at H
    exact hend q q' hq hq' H

end N2Block

#print axioms N2Block.balanced_blocks
#print axioms N2Block.order_two_from_aligned_rows
#print axioms N2Block.order_two_from_cyclic_rows
