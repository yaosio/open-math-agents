import OMAReductions.R_de_bruijn_minimum_discrepancy_R1

-- Credit: @yaosio
-- Cycle-partner lemma proof includes assistance from Astra 6.3.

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


-- Direct connection forward order-two window injectivity for aligned rows.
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


/-! Module LatinProlong -/


/-! Prolonging a Latin square along a transversal preserves the Latin property.
The proof is type-generic, with no cardinality assumption. -/
namespace LatinProlong

def Bij {A B : Type} (f : A  →  B) : Prop :=
  Function.Injective f ∧ Function.Surjective f

def lift {A B : Type} (f : A  →  B) : Option A  →  Option B
  | none => none
  | some a => some (f a)

def bump {A B : Type} [DecidableEq A] (f : A  →  B) (x : A) :
    Option A  →  Option B
  | none => some (f x)
  | some y => if y = x then none else some (f y)

theorem lift_bij {A B : Type} (f : A  →  B) (hf : Bij f) : Bij (lift f) := by
  refine ⟨?_,?_⟩
  · intro a b h
    cases a <;> cases b <;> simp [lift] at h ⊢
    exact hf.1 h
  · intro b
    cases b with
    | none => exact ⟨none,rfl⟩
    | some b =>
      obtain ⟨a,ha⟩ := hf.2 b
      exact ⟨some a, by simp [lift,ha]⟩

theorem bump_bij {A B : Type} [DecidableEq A] (f : A  →  B) (x : A)
    (hf : Bij f) : Bij (bump f x) := by
  refine ⟨?_,?_⟩
  · intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        by_cases hb : b = x
        · simp [bump,hb] at h
        · simp [bump,hb] at h
          exact False.elim (hb (hf.1 h).symm)
    | some a =>
      cases b with
      | none =>
        by_cases ha : a = x
        · simp [bump,ha] at h
        · simp [bump,ha] at h
          exact False.elim (ha (hf.1 h))
      | some b =>
        by_cases ha : a = x <;> by_cases hb : b = x
        · simp [ha,hb]
        · simp [bump,ha,hb] at h
        · simp [bump,ha,hb] at h
        · simp [bump,ha,hb] at h
          exact congrArg some (hf.1 h)
  · intro b
    cases b with
    | none => exact ⟨some x, by simp [bump]⟩
    | some b =>
      obtain ⟨y,hy⟩ := hf.2 b
      by_cases h : y = x
      · exact ⟨none, by simp [bump,← h,hy]⟩
      · exact ⟨some y, by simp [bump,h,hy]⟩

theorem comp_bij {A B C : Type} (f : A  →  B) (g : B  →  C)
    (hf : Bij f) (hg : Bij g) : Bij (fun a => g (f a)) := by
  refine ⟨fun a b h => hf.1 (hg.1 h),?_⟩
  intro c
  obtain ⟨b,hb⟩ := hg.2 c
  obtain ⟨a,ha⟩ := hf.2 b
  exact ⟨a,by simp [ha,hb]⟩

def Latin {A B C : Type} (L : A  →  B  →  C) : Prop :=
  (∀ a, Bij (L a)) ∧ (∀ b, Bij (fun a => L a b))

def prolong {A B C : Type} [DecidableEq B] (L : A  →  B  →  C)
    (t : A  →  B) (inv : B  →  A) : Option A  →  Option B  →  Option C
  | none, none => none
  | none, some b => some (L (inv b) b)
  | some a, none => some (L a (t a))
  | some a, some b => if b=t a then none else some (L a b)

theorem prolong_latin {A B C : Type} [DecidableEq A] [DecidableEq B]
    (L : A  →  B  →  C) (t : A  →  B) (inv : B  →  A)
    (hL : Latin L)
    (hl : ∀ a, inv (t a) = a)
    (hr : ∀ b, t (inv b) = b)
    (ht : Bij (fun a => L a (t a))) :
    Latin (prolong L t inv) := by
  have hinv : Bij inv := by
    refine ⟨?_,?_⟩
    · intro a b h
      rw [← hr a, ← hr b, h]
    · intro a
      exact ⟨t a,hl a⟩
  refine ⟨?_,?_⟩
  · intro a
    cases a with
    | none =>
      have he : prolong L t inv none = lift (fun b => L (inv b) (t (inv b))) := by
        funext b
        cases b <;> simp [prolong,lift,hr]
      rw [he]
      exact lift_bij _ (comp_bij inv (fun a => L a (t a)) hinv ht)
    | some a =>
      have he : prolong L t inv (some a) = bump (L a) (t a) := by
        funext b; cases b <;> rfl
      rw [he]
      exact bump_bij _ _ (hL.1 a)
  · intro b
    cases b with
    | none =>
      have he : (fun a => prolong L t inv a none) = lift (fun a => L a (t a)) := by
        funext a; cases a <;> rfl
      rw [he]
      exact lift_bij _ ht
    | some b =>
      have he : (fun a => prolong L t inv a (some b)) = bump (fun a => L a b) (inv b) := by
        funext a
        cases a with
        | none => rfl
        | some a =>
          have heq : b = t a ↔ a = inv b := by
            constructor
            · intro h; rw [h,hl]
            · intro h; rw [h,hr]
          simp [prolong,bump,heq]
      rw [he]
      exact bump_bij _ _ (hL.2 b)

end LatinProlong


/-! Module CycleSplice -/


/-! List-level identities used in the cycle-factorization argument.
They state exactly which directed arcs change on a two- or three-way splice. -/
namespace CycleSplice

def chain {A : Type} : List A  →  List (A × A)
  | a :: b :: t => (a,b) :: chain (b::t)
  | _ => []

def closed {A : Type} (p : List A) (h : p ≠ []) : List (A × A) :=
  chain p ++ [(p.getLast h,p.head h)]

theorem chain_append {A : Type} (p q : List A) (hp : p ≠ []) (hq : q ≠ []) :
    chain (p++q) = chain p ++ [(p.getLast hp,q.head hq)] ++ chain q := by
  induction p with
  | nil => simp at hp
  | cons a p ih =>
    cases p with
    | nil =>
      cases q with
      | nil => simp at hq
      | cons b q => rfl
    | cons b p =>
      have h : b::p ≠ [] := by simp
      simp only [List.cons_append,chain,List.cons_append,List.getLast_cons h]
      apply congrArg (List.cons (a,b))
      simpa only [List.cons_append] using ih h

theorem two_cycle_join {A : Type} (p q : List A) (hp : p ≠ []) (hq : q ≠ [])
    (h : p++q ≠ []) :
    closed (p++q) h =
      chain p ++ [(p.getLast hp,q.head hq)] ++ chain q ++
      [(q.getLast hq,p.head hp)] := by
  unfold closed
  rw [chain_append p q hp hq]
  simp [List.getLast_append_right hq, List.head_append_left hp]

theorem three_cycle_join {A : Type} (p q r : List A) (hp : p ≠ []) (hq : q ≠ [])
    (hr : r ≠ []) (h : (p++q)++r ≠ []) :
    closed ((p++q)++r) h =
      chain p ++ [(p.getLast hp,q.head hq)] ++ chain q ++
      [(q.getLast hq,r.head hr)] ++ chain r ++ [(r.getLast hr,p.head hp)] := by
  have hpq : p++q ≠ [] := by
    cases p <;> simp_all
  unfold closed
  rw [chain_append (p++q) r hpq hr, chain_append p q hp hq]
  have hl : ((p++q)++r).getLast h = r.getLast hr := List.getLast_append_right hr
  rw [hl]
  simp [List.getLast_append_right hq, List.head_append_left hp]

end CycleSplice


/-! Module CyclicLatin -/

namespace CyclicLatin

def Bij {A B : Type} (f : A  →  B) : Prop := Function.Injective f ∧ Function.Surjective f

theorem add_sub_right {m : Nat} (a b : Fin m) : a+b-b = a := by
  apply Fin.ext
  simp only [Fin.val_sub, Fin.val_add]
  rw [Nat.add_mod_mod]
  have hb := b.isLt
  rw [show m-b.val+(a.val+b.val)=m+a.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt a.isLt]

theorem sub_add_right {m : Nat} (a b : Fin m) : a-b+b = a := by
  apply Fin.ext
  simp only [Fin.val_sub, Fin.val_add]
  rw [Nat.mod_add_mod]
  have hb := b.isLt
  rw [show m-b.val+a.val+b.val=m+a.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt a.isLt]

theorem add_comm {m : Nat} (a b : Fin m) : a+b = b+a := by
  apply Fin.ext
  simp [Fin.val_add, Nat.add_comm]

theorem latin_add_row {m : Nat} (a : Fin m) : Bij (fun b : Fin m => a+b) := by
  refine ⟨?_,?_⟩
  · intro b c h
    change a+b=a+c at h
    rw [add_comm a b,add_comm a c] at h
    have he := congrArg (fun x : Fin m => x-a) h
    simpa [add_sub_right] using he
  · intro b
    exact ⟨b-a,by change a+(b-a)=b; rw [add_comm,sub_add_right]⟩

theorem latin_add_col {m : Nat} (b : Fin m) : Bij (fun a : Fin m => a+b) := by
  have H : (fun a : Fin m => a+b) = (fun a : Fin m => b+a) := by
    funext a; exact add_comm a b
  rw [H]
  exact latin_add_row b

theorem mod_double (m a : Nat) (ha : a  <  m) :
    (a+a) % m = if a+a  <  m then a+a else a+a-m := by
  split
  · rename_i h
    exact Nat.mod_eq_of_lt h
  · rename_i h
    have H : a+a = m+(a+a-m) := by omega
    calc
      (a+a) % m = (m+(a+a-m)) % m := congrArg (fun x => x % m) H
      _ = (a+a-m) % m := Nat.add_mod_left m _
      _ = a+a-m := Nat.mod_eq_of_lt (by omega)

theorem double_inj {m : Nat} (hm : m % 2=1) : Function.Injective (fun a : Fin m => a+a) := by
  intro a b h
  have he := congrArg Fin.val h
  simp only [Fin.val_add] at he
  rw [mod_double m a.val a.isLt, mod_double m b.val b.isLt] at he
  apply Fin.ext
  split at he <;> split at he <;> omega

theorem double_surj {m : Nat} (hm : m % 2=1) : Function.Surjective (fun a : Fin m => a+a) := by
  intro b
  have bm := b.isLt
  by_cases he : b.val % 2=0
  · let a : Fin m := ⟨b.val/2,by omega⟩
    refine ⟨a,Fin.ext ?_⟩
    change (a.val+a.val) % m = b.val
    rw [show a.val+a.val=b.val by simp [a]; omega, Nat.mod_eq_of_lt bm]
  · let a : Fin m := ⟨(b.val+m)/2,by omega⟩
    refine ⟨a,Fin.ext ?_⟩
    change (a.val+a.val) % m = b.val
    rw [show a.val+a.val=m+b.val by simp [a]; omega, Nat.add_mod_left,Nat.mod_eq_of_lt bm]


theorem add_assoc {m : Nat} (a b c : Fin m) : a+b+c = a+(b+c) := by
  apply Fin.ext
  simp only [Fin.val_add]
  rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

def half {m : Nat} (hm : m % 2=1) (b : Fin m) : Fin m :=
  if b.val % 2=0 then ⟨b.val/2,by have h:=b.isLt; omega⟩
  else ⟨(b.val+m)/2,by have h:=b.isLt; omega⟩

theorem double_half {m : Nat} (hm : m % 2=1) (b : Fin m) :
    half hm b + half hm b = b := by
  apply Fin.ext
  unfold half
  split
  · rename_i he
    simp only [Fin.val_add]
    have H : b.val/2+b.val/2 = b.val := by omega
    rw [H,Nat.mod_eq_of_lt b.isLt]
  · rename_i he
    simp only [Fin.val_add]
    have H : (b.val+m)/2+(b.val+m)/2 = m+b.val := by omega
    rw [H,Nat.add_mod_left,Nat.mod_eq_of_lt b.isLt]

theorem half_double {m : Nat} (hm : m % 2=1) (a : Fin m) :
    half hm (a+a) = a := by
  apply double_inj hm
  exact double_half hm (a+a)

theorem half_bij {m : Nat} (hm : m % 2=1) : Bij (half hm) := by
  refine ⟨?_,?_⟩
  · intro a b h
    have H := congrArg (fun x : Fin m => x+x) h
    simpa [double_half] using H
  · intro a
    exact ⟨a+a,half_double hm a⟩

def idempotentSquare {m : Nat} (hm : m % 2=1) (a b : Fin m) : Fin m :=
  half hm (a+b)

theorem idempotent_diag {m : Nat} (hm : m % 2=1) (a : Fin m) :
    idempotentSquare hm a a = a := half_double hm a

theorem idempotent_row {m : Nat} (hm : m % 2=1) (a : Fin m) :
    Bij (idempotentSquare hm a) := by
  refine ⟨?_,?_⟩
  · intro b c h
    apply (latin_add_row a).1
    exact (half_bij hm).1 h
  · intro b
    obtain ⟨c,hc⟩ := (half_bij hm).2 b
    obtain ⟨d,hd⟩ := (latin_add_row a).2 c
    exact ⟨d,by simp [idempotentSquare,hd,hc]⟩

theorem idempotent_col {m : Nat} (hm : m % 2=1) (b : Fin m) :
    Bij (fun a => idempotentSquare hm a b) := by
  have E : (fun a => idempotentSquare hm a b) = idempotentSquare hm b := by
    funext a
    simp [idempotentSquare,add_comm a b]
  rw [E]
  exact idempotent_row hm b

theorem double_add {m : Nat} (a b : Fin m) : (a+b)+(a+b)=(a+a)+(b+b) := by
  rw [add_assoc, ← add_assoc b a b, add_comm b a, add_assoc, ← add_assoc]

theorem shifted_transversal_values {m : Nat} (hm : m % 2=1) (a x : Fin m) :
    idempotentSquare hm a (a+x) = a+half hm x := by
  apply double_inj hm
  change half hm (a+(a+x))+half hm (a+(a+x)) =
    (a+half hm x)+(a+half hm x)
  rw [double_half,double_add,double_half,add_assoc]

end CyclicLatin


/-! Module N2Latins -/


namespace N2Latins

open CyclicLatin LatinProlong

def base {m : Nat} (hm : m % 2=1) : Fin m  →  Fin m  →  Fin m := idempotentSquare hm

theorem base_latin {m : Nat} (hm : m % 2=1) : Latin (base hm) :=
  ⟨idempotent_row hm, idempotent_col hm⟩

def first {m : Nat} (hm : m % 2=1) : Option (Fin m)  →  Option (Fin m)  →  Option (Fin m) :=
  prolong (base hm) id id

theorem first_latin {m : Nat} (hm : m % 2=1) : Latin (first hm) := by
  apply prolong_latin (base hm) id id (base_latin hm) (fun _=>rfl) (fun _=>rfl)
  have he : (fun a => base hm a (id a)) = id := by
    funext a
    exact idempotent_diag hm a
  rw [he]
  exact ⟨fun _ _ h=>h,fun a=>⟨a,rfl⟩⟩

def one (m : Nat) (hm : 1  <  m) : Fin m := ⟨1,hm⟩

def zero (m : Nat) (hm : 1  <  m) : Fin m := ⟨0,by omega⟩

theorem add_zero {m : Nat} (hm : 1  <  m) (a : Fin m) : a+zero m hm = a := by
  apply Fin.ext
  simp [Fin.val_add,zero,Nat.mod_eq_of_lt a.isLt]

theorem shift_ne {m : Nat} (hm : 1  <  m) (a : Fin m) : a+one m hm ≠ a := by
  intro h
  have h' : a+one m hm = a+zero m hm := by rw [h,add_zero]
  have h'' := (latin_add_row a).1 h'
  have hval := congrArg Fin.val h''
  simp [one,zero] at hval

def shift {m : Nat} (hm : 1 < m) : Option (Fin m)  →  Option (Fin m) :=
  lift (fun a => a+one m hm)

def unshift {m : Nat} (hm : 1 < m) : Option (Fin m)  →  Option (Fin m) :=
  lift (fun a => a-one m hm)

theorem shift_left {m : Nat} (hm : 1 < m) (a : Option (Fin m)) :
    unshift hm (shift hm a) = a := by
  cases a <;> simp [unshift,shift,lift,add_sub_right]

theorem shift_right {m : Nat} (hm : 1 < m) (a : Option (Fin m)) :
    shift hm (unshift hm a) = a := by
  cases a <;> simp [unshift,shift,lift,sub_add_right]

theorem first_transversal {m : Nat} (ho : m % 2=1) (hm : 1 < m) :
    LatinProlong.Bij (fun a => first ho a (shift hm a)) := by
  have E : (fun a => first ho a (shift hm a)) =
    lift (fun a => a+half ho (one m hm)) := by
    funext a
    cases a with
    | none => rfl
    | some a =>
      simp [first,shift,lift,prolong,shift_ne hm a,base,shifted_transversal_values]
  rw [E]
  exact lift_bij _ (latin_add_col _)

def second {m : Nat} (ho : m % 2=1) (hm : 1 < m) :
    Option (Option (Fin m))  →  Option (Option (Fin m))  →  Option (Option (Fin m)) :=
  prolong (first ho) (shift hm) (unshift hm)

theorem second_latin {m : Nat} (ho : m % 2=1) (hm : 1 < m) : Latin (second ho hm) :=
  prolong_latin (first ho) (shift hm) (unshift hm) (first_latin ho)
    (shift_left hm) (shift_right hm) (first_transversal ho hm)

end N2Latins


/-! Module N2SecondTrans -/


namespace N2SecondTrans
open CyclicLatin LatinProlong N2Latins

def swapVal {A : Type} [DecidableEq A] (a b x : A) : A :=
  if x = a then b else if x = b then a else x

theorem swap_involutive {A : Type} [DecidableEq A] (a b : A) :
    ∀ x, swapVal a b (swapVal a b x) = x := by
  intro x
  by_cases h : a=b
  · subst b
    by_cases hx : x=a <;> simp [swapVal,hx]
  · by_cases hx : x=a
    · subst x
      simp [swapVal,h,Ne.symm h]
    · by_cases hy : x=b
      · subst x
        simp [swapVal,h,Ne.symm h]
      · simp [swapVal,hx,hy]

theorem swap_bij {A : Type} [DecidableEq A] (a b : A) : LatinProlong.Bij (swapVal a b) := by
  have h := swap_involutive a b
  refine ⟨?_,?_⟩
  · intro x y he
    have H := congrArg (swapVal a b) he
    simpa [h] using H
  · intro x
    exact ⟨swapVal a b x,h x⟩

def small (m : Nat) (hm : 4  <  m) (i : Nat) (hi : i  ≤  4) : Fin m := ⟨i,by omega⟩
def old {m : Nat} (a : Fin m) : Option (Option (Fin m)) := some (some a)
def e {m : Nat} : Option (Option (Fin m)) := some none
def f {m : Nat} : Option (Option (Fin m)) := none

def s0 (m : Nat) (hm : 4 < m) := small m hm 0 (by decide)
def s1 (m : Nat) (hm : 4 < m) := small m hm 1 (by decide)
def s2 (m : Nat) (hm : 4 < m) := small m hm 2 (by decide)
def s3 (m : Nat) (hm : 4 < m) := small m hm 3 (by decide)
def s4 (m : Nat) (hm : 4 < m) := small m hm 4 (by decide)

def liftTwice {m : Nat} (p : Fin m  →  Fin m) : Option (Option (Fin m))  →  Option (Option (Fin m)) :=
  lift (lift p)

def colMap {m : Nat} (hm : 4  <  m) : Option (Option (Fin m))  →  Option (Option (Fin m)) :=
  fun x => swapVal (old (s3 m hm)) e (swapVal (old (s2 m hm)) (old (s4 m hm))
    (liftTwice (fun a => a+s2 m hm) x))

def valueMap {m : Nat} (hm : 4  <  m) : Option (Option (Fin m))  →  Option (Option (Fin m)) :=
  fun x => swapVal (old (s3 m hm)) e (swapVal (old (s1 m hm)) (old (s2 m hm))
    (liftTwice (fun a => a+s1 m hm) x))

theorem colMap_bij {m : Nat} (hm : 4  <  m) : LatinProlong.Bij (colMap hm) := by
  unfold colMap
  exact comp_bij (fun x => swapVal (old (s2 m hm)) (old (s4 m hm)) (liftTwice (fun a => a+s2 m hm) x)) (swapVal (old (s3 m hm)) e)
    (comp_bij (liftTwice (fun a => a+s2 m hm)) (swapVal (old (s2 m hm)) (old (s4 m hm)))
      (lift_bij _ (lift_bij _ (latin_add_col (s2 m hm)))) (swap_bij _ _)) (swap_bij _ _)

theorem valueMap_bij {m : Nat} (hm : 4  <  m) : LatinProlong.Bij (valueMap hm) := by
  unfold valueMap
  exact comp_bij (fun x => swapVal (old (s1 m hm)) (old (s2 m hm)) (liftTwice (fun a => a+s1 m hm) x)) (swapVal (old (s3 m hm)) e)
    (comp_bij (liftTwice (fun a => a+s1 m hm)) (swapVal (old (s1 m hm)) (old (s2 m hm)))
      (lift_bij _ (lift_bij _ (latin_add_col (s1 m hm)))) (swap_bij _ _)) (swap_bij _ _)

-- Arithmetic for bounded additions in the five special residues.
theorem small_add {m : Nat} (hm : 4 < m) (a b : Nat) (h : a+b ≤ 4) :
    small m hm a (by omega) + small m hm b (by omega) = small m hm (a+b) h := by
  apply Fin.ext
  simp [Fin.val_add,small,Nat.mod_eq_of_lt (show a+b < m by omega)]

theorem half_two {m : Nat} (ho : m % 2=1) (hm : 4 < m) :
    half ho (s2 m hm) = s1 m hm := by
  apply double_inj ho
  change half ho (s2 m hm) + half ho (s2 m hm) = s1 m hm + s1 m hm
  rw [double_half]
  exact (small_add hm 1 1 (by decide)).symm

theorem first_width {m : Nat} (ho : m % 2=1) (a b : Fin m) (h : b≠a) :
    first ho (some a) (some b) = some (base ho a b) := by
  simp [first,prolong,h]

theorem second_old_generic {m : Nat} (ho : m % 2=1) (hm : 4 < m) (a : Fin m) :
    second ho (by omega : 1 < m) (old a) (old (a+s2 m hm)) =
      old (a+s1 m hm) := by
  have neq1 : a+s2 m hm ≠ a+one m (by omega) := by
    intro H
    have E := (latin_add_row a).1 H
    have V := congrArg Fin.val E
    simp [s2,small,one] at V
  have neq2 : a+s2 m hm ≠ a := by
    intro H
    have E := (latin_add_row a).1 (H.trans (add_zero (by omega : 1 < m) a).symm)
    have V := congrArg Fin.val E
    simp [s2,small,zero] at V
  simp [second,prolong,shift,lift,old,first,neq1,neq2,base,shifted_transversal_values,half_two ho hm]


theorem s0_add_s2 {m : Nat} (hm : 4 < m) : s0 m hm+s2 m hm=s2 m hm :=
  small_add hm 0 2 (by decide)
theorem s1_add_s2 {m : Nat} (hm : 4 < m) : s1 m hm+s2 m hm=s3 m hm :=
  small_add hm 1 2 (by decide)
theorem s2_add_s2 {m : Nat} (hm : 4 < m) : s2 m hm+s2 m hm=s4 m hm :=
  small_add hm 2 2 (by decide)
theorem s0_add_s1 {m : Nat} (hm : 4 < m) : s0 m hm+s1 m hm=s1 m hm :=
  small_add hm 0 1 (by decide)
theorem s1_add_s1 {m : Nat} (hm : 4 < m) : s1 m hm+s1 m hm=s2 m hm :=
  small_add hm 1 1 (by decide)
theorem s2_add_s1 {m : Nat} (hm : 4 < m) : s2 m hm+s1 m hm=s3 m hm :=
  small_add hm 2 1 (by decide)

@[simp] theorem small_eq_iff {m : Nat} (hm : 4 < m) (a b : Nat) (ha : a ≤ 4) (hb : b ≤ 4) :
    small m hm a ha = small m hm b hb ↔ a=b := by
  constructor
  · intro h
    exact congrArg Fin.val h
  · intro h; subst b; rfl

theorem half_four {m : Nat} (ho : m % 2=1) (hm : 4 < m) :
    half ho (s4 m hm) = s2 m hm := by
  apply double_inj ho
  change half ho (s4 m hm) + half ho (s4 m hm) = s2 m hm + s2 m hm
  rw [double_half,s2_add_s2]

theorem second_transversal_values {m : Nat} (ho : m % 2=1) (hm : 4 < m) :
    ∀ x, second ho (by omega : 1 < m) x (colMap hm x) = valueMap hm x := by
  intro x
  cases x with
  | none => rfl
  | some x =>
    cases x with
    | none =>
      simp [colMap,valueMap,liftTwice,lift,swapVal,old,e,second,prolong,shift,unshift,first,base,s0,s1,s2,s3,s4,small,idempotent_diag]
    | some a =>
      by_cases A0 : a = s0 m hm
      · subst a
        simp only [colMap,valueMap,liftTwice,lift]
        rw [s0_add_s2,s0_add_s1]
        simp [swapVal,old,e,s0,s1,s2,s3,s4]
        have hh : s0 m hm + one m (by omega) = s1 m hm := s0_add_s1 hm
        simp only [second,prolong,shift,lift,Option.some.injEq]
        change (if s4 m hm = s0 m hm + one m (by omega) then none else some (first ho (some (s0 m hm)) (some (s4 m hm)))) = old (s2 m hm)
        rw [hh]
        simp [s0,s1,s2,s4,small_eq_iff,first,prolong,old,base]
        change half ho (s0 m hm+s4 m hm) = s2 m hm
        rw [show s0 m hm+s4 m hm=s4 m hm from small_add hm 0 4 (by decide)]
        exact half_four ho hm
      · by_cases A1 : a = s1 m hm
        · subst a
          simp only [colMap,valueMap,liftTwice,lift]
          rw [s1_add_s2,s1_add_s1]
          simp [swapVal,old,e,s0,s1,s2,s3,s4]
          simp [second,prolong,shift,lift,first,base,idempotent_diag]
        · by_cases A2 : a = s2 m hm
          · subst a
            simp only [colMap,valueMap,liftTwice,lift]
            rw [s2_add_s2,s2_add_s1]
            simp [swapVal,old,e,s0,s1,s2,s3,s4]
            have hh : s2 m hm + one m (by omega) = s3 m hm := s2_add_s1 hm
            simp only [second,prolong,shift,lift,Option.some.injEq]
            change (if s2 m hm = s2 m hm + one m (by omega) then none else some (first ho (some (s2 m hm)) (some (s2 m hm)))) = e
            rw [hh]
            simp [s2,s3,first,prolong,e]
          · have N2 : a+s2 m hm≠s2 m hm := by
              intro h; apply A0; exact (latin_add_col (s2 m hm)).1 (h.trans (s0_add_s2 hm).symm)
            have N3 : a+s2 m hm≠s3 m hm := by
              intro h; apply A1; exact (latin_add_col (s2 m hm)).1 (h.trans (s1_add_s2 hm).symm)
            have N4 : a+s2 m hm≠s4 m hm := by
              intro h; apply A2; exact (latin_add_col (s2 m hm)).1 (h.trans (s2_add_s2 hm).symm)
            have M1 : a+s1 m hm≠s1 m hm := by
              intro h; apply A0; exact (latin_add_col (s1 m hm)).1 (h.trans (s0_add_s1 hm).symm)
            have M2 : a+s1 m hm≠s2 m hm := by
              intro h; apply A1; exact (latin_add_col (s1 m hm)).1 (h.trans (s1_add_s1 hm).symm)
            have M3 : a+s1 m hm≠s3 m hm := by
              intro h; apply A2; exact (latin_add_col (s1 m hm)).1 (h.trans (s2_add_s1 hm).symm)
            simpa [colMap,valueMap,liftTwice,lift,swapVal,old,e,N2,N3,N4,M1,M2,M3]
              using second_old_generic ho hm a

theorem second_transversal {m : Nat} (ho : m % 2=1) (hm : 4 < m) :
    LatinProlong.Bij (fun x => second ho (by omega : 1 < m) x (colMap hm x)) := by
  have he : (fun x => second ho (by omega : 1 < m) x (colMap hm x)) = valueMap hm := by
    funext x
    exact second_transversal_values ho hm x
  rw [he]
  exact valueMap_bij hm

end N2SecondTrans


/-! Module PathDouble -/


namespace PathDouble
open LatinProlong CycleSplice

def UniquePred {A : Type} (p : A  →  Prop) : Prop := ∃ a, p a ∧ ∀ b, p b  →  b=a

structure System (A : Type) where
  row : A  →  List A
  finish : A  →  A
  start_eq : ∀ a, (row a).head? = some a
  finish_eq : ∀ a, (row a).getLast? = some (finish a)
  nodup : ∀ a, (row a).Nodup
  full : ∀ a b, b ∈ row a
  finish_bij : Bij finish
  cover : ∀ a b, a ≠ b  →  UniquePred (fun i => (a,b) ∈ chain (row i))

structure AlternatingRows (A : Type) where
  row : A  →  List (Sum A A)
  start_eq : ∀ a, (row a).head? = some (.inr a)
  finish_eq : ∀ a, (row a).getLast? = some (.inl a)
  nodup : ∀ a, (row a).Nodup
  full : ∀ a b, b ∈ row a
  noAA : ∀ a b i, (Sum.inl a,Sum.inl b) ∉ chain (row i)
  noBB : ∀ a b i, (Sum.inr a,Sum.inr b) ∉ chain (row i)
  noMatch : ∀ a i, (Sum.inl a,Sum.inr a) ∉ chain (row i)
  coverAB : ∀ a b, a ≠ b  →  UniquePred (fun i => (Sum.inl a,Sum.inr b) ∈ chain (row i))
  coverBA : ∀ a b, UniquePred (fun i => (Sum.inr a,Sum.inl b) ∈ chain (row i))

theorem rowNonempty {A : Type} (P : System A) (a : A) : P.row a ≠ [] := by
  intro h
  have hs := P.start_eq a
  rw [h] at hs
  simp at hs

theorem chain_map {A B : Type} (f : A → B) (l : List A) :
    chain (l.map f) = (chain l).map (fun p => (f p.1,f p.2)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [List.map_cons,chain]
      apply congrArg (List.cons (f a,f b))
      simpa only [List.map_cons] using ih

def heavy {A : Type} (P Q : System A) (a : A) : List (Sum A A) :=
  (P.row a).map Sum.inl ++ (Q.row (P.finish a)).map Sum.inr

theorem heavy_start {A : Type} (P Q : System A) (a : A) :
    (heavy P Q a).head? = some (Sum.inl a) := by
  simp [heavy,List.head?_append,List.head?_map,P.start_eq]

theorem heavy_finish {A : Type} (P Q : System A) (a : A) :
    (heavy P Q a).getLast? = some (Sum.inr (Q.finish (P.finish a))) := by
  simp [heavy,List.getLast?_append,List.getLast?_map,Q.finish_eq]

theorem heavy_nodup {A : Type} (P Q : System A) (a : A) : (heavy P Q a).Nodup := by
  unfold heavy
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · exact List.Pairwise.map Sum.inl (fun a b h e=>h (Sum.inl.inj e)) (P.nodup a)
  · exact List.Pairwise.map Sum.inr (fun a b h e=>h (Sum.inr.inj e)) (Q.nodup (P.finish a))
  · intro x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    simp

theorem heavy_full {A : Type} (P Q : System A) (a : A) (b : Sum A A) :
    b ∈ heavy P Q a := by
  unfold heavy
  apply List.mem_append.mpr
  cases b with
  | inl b => exact Or.inl (List.mem_map.mpr ⟨b,P.full a b,rfl⟩)
  | inr b => exact Or.inr (List.mem_map.mpr ⟨b,Q.full (P.finish a) b,rfl⟩)

theorem heavy_arcs {A : Type} (P Q : System A) (a : A) :
    chain (heavy P Q a) =
      (chain (P.row a)).map (fun p => (Sum.inl p.1,Sum.inl p.2)) ++
      [(Sum.inl (P.finish a),Sum.inr (P.finish a))] ++
      (chain (Q.row (P.finish a))).map (fun p => (Sum.inr p.1,Sum.inr p.2)) := by
  unfold heavy
  have hp : (P.row a).map (Sum.inl : A → Sum A A) ≠ [] := by
    intro h
    have he := P.start_eq a
    have hm := congrArg List.head? h
    rw [List.head?_map,he] at hm
    simp at hm
  have hq : (Q.row (P.finish a)).map (Sum.inr : A → Sum A A) ≠ [] := by
    intro h
    have he := Q.start_eq (P.finish a)
    have hm := congrArg List.head? h
    rw [List.head?_map,he] at hm
    simp at hm
  rw [chain_append _ _ hp hq,chain_map,chain_map]
  have H : ((P.row a).map (Sum.inl : A → Sum A A)).getLast hp = Sum.inl (P.finish a) := by
    have he := P.finish_eq a
    have hm := List.getLast?_eq_some_getLast hp
    rw [List.getLast?_map,he] at hm
    exact (Option.some.inj hm).symm
  have J : ((Q.row (P.finish a)).map (Sum.inr : A → Sum A A)).head hq = Sum.inr (P.finish a) := by
    have he := Q.start_eq (P.finish a)
    have hm := List.head?_eq_some_head hq
    rw [List.head?_map,he] at hm
    exact (Option.some.inj hm).symm
  rw [H,J]

theorem heavyAA {A : Type} (P Q : System A) (a b i : A) :
    (Sum.inl a,Sum.inl b) ∈ chain (heavy P Q i) ↔ (a,b) ∈ chain (P.row i) := by
  rw [heavy_arcs]
  simp [List.mem_map]

theorem heavyBB {A : Type} (P Q : System A) (a b i : A) :
    (Sum.inr a,Sum.inr b) ∈ chain (heavy P Q i) ↔ (a,b) ∈ chain (Q.row (P.finish i)) := by
  rw [heavy_arcs]
  simp [List.mem_map]

theorem heavyAB {A : Type} (P Q : System A) (a b i : A) :
    (Sum.inl a,Sum.inr b) ∈ chain (heavy P Q i) ↔ P.finish i=a ∧ a=b := by
  rw [heavy_arcs]
  simp [List.mem_map]
  constructor
  · intro ⟨h,j⟩
    exact ⟨h.symm,h.trans j.symm⟩
  · intro ⟨h,j⟩
    exact ⟨h.symm,(h.trans j).symm⟩

theorem heavyBA {A : Type} (P Q : System A) (a b i : A) :
    (Sum.inr a,Sum.inl b) ∉ chain (heavy P Q i) := by
  rw [heavy_arcs]
  simp [List.mem_map]


theorem unique_left {A B : Type} (p : Sum A B  →  Prop) (q : A  →  Prop)
    (h : UniquePred q) (hL : ∀ a, p (.inl a) ↔ q a) (hR : ∀ b, ¬ p (.inr b)) :
    UniquePred p := by
  obtain ⟨a,ha,hu⟩ := h
  refine ⟨.inl a,(hL a).2 ha,?_⟩
  intro x hx
  cases x with
  | inl b => exact congrArg Sum.inl (hu b ((hL b).1 hx))
  | inr b => exact False.elim (hR b hx)

theorem unique_right {A B : Type} (p : Sum A B  →  Prop) (q : B  →  Prop)
    (h : UniquePred q) (hR : ∀ b, p (.inr b) ↔ q b) (hL : ∀ a, ¬ p (.inl a)) :
    UniquePred p := by
  obtain ⟨b,hb,hu⟩ := h
  refine ⟨.inr b,(hR b).2 hb,?_⟩
  intro x hx
  cases x with
  | inl a => exact False.elim (hL a hx)
  | inr c => exact congrArg Sum.inr (hu c ((hR c).1 hx))

theorem unique_comp {A B : Type} (p : B  →  Prop) (f : A  →  B) (hp : UniquePred p) (hf : Bij f) :
    UniquePred (fun a=>p (f a)) := by
  obtain ⟨b,hb,hᵤ⟩ := hp
  obtain ⟨a,ha⟩ := hf.2 b
  exact ⟨a,by change p (f a); rw [ha]; exact hb,fun x hx => hf.1 ((hᵤ (f x) hx).trans ha.symm)⟩

theorem unique_fiber {A B : Type} (f : A  →  B) (hf : Bij f) (b : B) :
    UniquePred (fun a=>f a=b) := by
  obtain ⟨a,ha⟩ := hf.2 b
  exact ⟨a,ha,fun x hx => hf.1 (hx.trans ha.symm)⟩

def doubleRow {A : Type} (P Q : System A) (R : AlternatingRows A) :
    Sum A A  →  List (Sum A A)
  | .inl a => heavy P Q a
  | .inr a => R.row a

def doubleEnd {A : Type} (P Q : System A) : Sum A A  →  Sum A A
  | .inl a => .inr (Q.finish (P.finish a))
  | .inr a => .inl a

theorem doubleEnd_bij {A : Type} (P Q : System A) : Bij (doubleEnd P Q) := by
  refine ⟨?_,?_⟩
  · intro a b h
    cases a <;> cases b <;> simp [doubleEnd] at h ⊢
    · exact P.finish_bij.1 (Q.finish_bij.1 h)
    · exact h
  · intro a
    cases a with
    | inl a => exact ⟨.inr a,rfl⟩
    | inr a =>
      obtain ⟨b,hb⟩ := Q.finish_bij.2 a
      obtain ⟨c,hc⟩ := P.finish_bij.2 b
      exact ⟨.inl c,by simp [doubleEnd,hc,hb]⟩

theorem double_cover {A : Type} (P Q : System A) (R : AlternatingRows A)
    (a b : Sum A A) (hne : a≠b) : UniquePred (fun i=>(a,b) ∈ chain (doubleRow P Q R i)) := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have neq : a≠b := fun h => hne (congrArg Sum.inl h)
      exact unique_left _ _ (P.cover a b neq) (heavyAA P Q a b) (R.noAA a b)
    | inr b =>
      by_cases he : a=b
      · subst b
        apply unique_left _ _ (unique_fiber P.finish P.finish_bij a)
        · intro i
          simpa [doubleRow] using heavyAB P Q a a i
        · exact R.noMatch a
      · apply unique_right _ _ (R.coverAB a b he)
        · intro i; rfl
        · intro i H
          exact he ((heavyAB P Q a b i).1 H).2
  | inr a =>
    cases b with
    | inl b =>
      exact unique_right _ _ (R.coverBA a b) (fun _=>Iff.rfl) (heavyBA P Q a b)
    | inr b =>
      have neq : a≠b := fun h => hne (congrArg Sum.inr h)
      exact unique_left _ _ (unique_comp _ P.finish (Q.cover a b neq) P.finish_bij)
        (heavyBB P Q a b) (R.noBB a b)

def double {A : Type} (P Q : System A) (R : AlternatingRows A) : System (Sum A A) where
  row := doubleRow P Q R
  finish := doubleEnd P Q
  start_eq := by
    intro a; cases a with
    | inl a => exact heavy_start P Q a
    | inr a => exact R.start_eq a
  finish_eq := by
    intro a; cases a with
    | inl a => exact heavy_finish P Q a
    | inr a => exact R.finish_eq a
  nodup := by
    intro a; cases a with
    | inl a => exact heavy_nodup P Q a
    | inr a => exact R.nodup a
  full := by
    intro a b; cases a with
    | inl a => exact heavy_full P Q a b
    | inr a => exact R.full a b
  finish_bij := doubleEnd_bij P Q
  cover := double_cover P Q R

end PathDouble


/-! Module PairedRows -/


namespace PairedRows
open PathDouble LatinProlong CycleSplice

def paired {A : Type} (g : A  →  A) : List A  →  List (Sum A A)
  | [] => []
  | a::l => .inr (g a) :: .inl a :: paired g l

@[simp] theorem paired_head {A : Type} (g : A → A) (a : A) (l : List A) :
    (paired g (a::l)).head? = some (.inr (g a)) := rfl

theorem paired_last {A : Type} (g : A → A) (l : List A) :
    (paired g l).getLast? = l.getLast?.map Sum.inl := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [paired,List.getLast?_cons_cons]
      simpa only [paired,List.getLast?_cons_cons] using ih

theorem inl_mem {A : Type} (g : A → A) (a : A) (l : List A) :
    Sum.inl a ∈ paired g l ↔ a ∈ l := by
  induction l with
  | nil => simp [paired]
  | cons b l ih => simp [paired,ih]

theorem inr_mem {A : Type} (g : A → A) (b : A) (l : List A) :
    Sum.inr b ∈ paired g l ↔ ∃ a, a∈l ∧ g a=b := by
  induction l with
  | nil => simp [paired]
  | cons a l ih =>
    simp [paired,ih,eq_comm]

theorem nodup {A : Type} (g : A → A) (hg : Function.Injective g) (l : List A) (hl : l.Nodup) :
    (paired g l).Nodup := by
  induction l with
  | nil => simp [paired]
  | cons a l ih =>
    have h := List.nodup_cons.mp hl
    rw [paired,List.nodup_cons,List.nodup_cons]
    refine ⟨?_,?_,ih h.2⟩
    · simp only [List.mem_cons, not_or]
      refine ⟨by simp,?_⟩
      intro hx
      obtain ⟨x,hx,he⟩ := (inr_mem g (g a) l).1 hx
      exact h.1 ((hg he) ▸ hx)
    · intro hx
      exact h.1 ((inl_mem g a l).1 hx)

theorem full {A : Type} (g : A → A) (hg : Function.Surjective g) (l : List A)
    (hl : ∀ a,a∈l) : ∀ b,b∈paired g l := by
  intro b
  cases b with
  | inl a => exact (inl_mem g a l).2 (hl a)
  | inr b =>
    obtain ⟨a,ha⟩ := hg b
    exact (inr_mem g b l).2 ⟨a,hl a,ha⟩

theorem noAA {A : Type} (g : A → A) (a b : A) (l : List A) :
    (Sum.inl a,Sum.inl b) ∉ chain (paired g l) := by
  induction l with
  | nil => simp [paired,chain]
  | cons x l ih =>
    cases l with
    | nil => simp [paired,chain]
    | cons y l =>
      simp only [paired,chain] at ih ⊢
      simpa using ih

theorem noBB {A : Type} (g : A → A) (a b : A) (l : List A) :
    (Sum.inr a,Sum.inr b) ∉ chain (paired g l) := by
  induction l with
  | nil => simp [paired,chain]
  | cons x l ih =>
    cases l with
    | nil => simp [paired,chain]
    | cons y l =>
      simp only [paired,chain] at ih ⊢
      simpa using ih

theorem arcBA {A : Type} (g : A → A) (a b : A) (l : List A) :
    (Sum.inr b,Sum.inl a) ∈ chain (paired g l) ↔ a ∈ l ∧ g a=b := by
  induction l with
  | nil => simp [paired,chain]
  | cons x l ih =>
    cases l with
    | nil =>
      simp [paired,chain]
      constructor
      · intro ⟨h,e⟩; exact ⟨e,by rw [e,h]⟩
      · intro ⟨h,e⟩; exact ⟨by rw [← h,e],h⟩
    | cons y l =>
      have E : chain (paired g (x::y::l)) =
        (Sum.inr (g x),Sum.inl x) :: (Sum.inl x,Sum.inr (g y)) :: chain (paired g (y::l)) := rfl
      rw [E]
      simp only [List.mem_cons,Prod.mk.injEq,Sum.inr.injEq,Sum.inl.injEq,Sum.inr_ne_inl, false_and,
        false_or,ih]
      constructor
      · intro h
        rcases h with ⟨h,e⟩|⟨h,e⟩
        · exact ⟨Or.inl e,by rw [e,← h]⟩
        · exact ⟨Or.inr h,e⟩
      · intro ⟨h,e⟩
        rcases h with h|h
        · exact Or.inl ⟨by rw [←h,e],h⟩
        · exact Or.inr ⟨h,e⟩

theorem arcAB {A : Type} (g : A → A) (a b : A) (l : List A) :
    (Sum.inl a,Sum.inr b) ∈ chain (paired g l) ↔ ∃ c, (a,c)∈chain l ∧ g c=b := by
  induction l with
  | nil => simp [paired,chain]
  | cons x l ih =>
    cases l with
    | nil => simp [paired,chain]
    | cons y l =>
      have E : chain (paired g (x::y::l)) =
        (Sum.inr (g x),Sum.inl x) :: (Sum.inl x,Sum.inr (g y)) :: chain (paired g (y::l)) := rfl
      rw [E]
      simp only [List.mem_cons,Prod.mk.injEq,Sum.inl_ne_inr, false_and,false_or,
        Sum.inl.injEq,Sum.inr.injEq,chain,ih]
      constructor
      · intro h
        rcases h with ⟨h,e⟩|⟨c,h,e⟩
        · exact ⟨y,Or.inl ⟨h,rfl⟩,e.symm⟩
        · exact ⟨c,Or.inr h,e⟩
      · intro ⟨c,h,e⟩
        rcases h with ⟨h,j⟩|h
        · subst c
          exact Or.inl ⟨h,e.symm⟩
        · exact Or.inr ⟨c,h,e⟩

end PairedRows

/-! Module BuildAlternating -/

namespace BuildAlternating
open LatinProlong PathDouble CycleSplice PairedRows

structure CyclicOrder (A : Type) where
  next : A → A
  prev : A → A
  left : ∀ a, prev (next a)=a
  right : ∀ a, next (prev a)=a
  row : A → List A
  head : ∀ a, (row a).head?=some a
  last : ∀ a, (row a).getLast?=some (prev a)
  nodup : ∀ a, (row a).Nodup
  full : ∀ a b, b∈row a
  arcs : ∀ s a b, (a,b)∈chain (row s) ↔ a≠prev s ∧ b=next a

noncomputable def inverse {A B : Type} (f : A → B) (hf : Bij f) (b : B) : A :=
  Classical.choose (hf.2 b)

theorem inverse_right {A B : Type} (f : A → B) (hf : Bij f) (b : B) :
    f (inverse f hf b)=b := Classical.choose_spec (hf.2 b)

theorem inverse_left {A B : Type} (f : A → B) (hf : Bij f) (a : A) :
    inverse f hf (f a)=a := hf.1 (inverse_right f hf (f a))

variable {A : Type} (O : CyclicOrder A) (L : A → A → A) (hL : Latin L)
    (t : A → A) (ht : Bij t) (hc : Bij (fun a=>L a (t a)))

noncomputable def g (s a : A) : A :=
  inverse t ht (inverse (L (O.prev a)) (hL.1 (O.prev a)) (L s (t s)))

theorem g_iff (s a b : A) :
    g O L hL t ht s a=b ↔ L (O.prev a) (t b)=L s (t s) := by
  unfold g
  constructor
  · intro h
    rw [←h,inverse_right t ht, inverse_right (L (O.prev a)) (hL.1 (O.prev a))]
  · intro h
    apply ht.1
    rw [inverse_right t ht]
    apply (hL.1 _).1
    rw [inverse_right (L (O.prev a)) (hL.1 (O.prev a)),h]

theorem g_bij (s : A) : Bij (g O L hL t ht s) := by
  refine ⟨?_,?_⟩
  · intro a b h
    have h1 := (g_iff O L hL t ht s a (g O L hL t ht s a)).1 rfl
    have h2 := (g_iff O L hL t ht s b (g O L hL t ht s a)).1 h.symm
    have H := (hL.2 _).1 (h1.trans h2.symm)
    rw [← O.right a,← O.right b,H]
  · intro b
    obtain ⟨a,ha⟩ := (hL.2 (t b)).2 (L s (t s))
    exact ⟨O.next a,(g_iff O L hL t ht s (O.next a) b).2 (by rw [O.left]; exact ha)⟩

theorem g_next_self (s : A) : g O L hL t ht s (O.next s)=s := by
  exact (g_iff O L hL t ht s (O.next s) s).2 (by rw [O.left])

noncomputable def altRow (s : A) : List (Sum A A) :=
  paired (g O L hL t ht s) (O.row (O.next s))

theorem alt_head (s:A) : (altRow O L hL t ht s).head?=some (.inr s) := by
  unfold altRow
  have h := O.head (O.next s)
  generalize he : O.row (O.next s)=l at h ⊢
  cases l with
  | nil => simp at h
  | cons a l =>
    simp only [List.head?_cons,Option.some.injEq] at h
    subst a
    rw [paired_head,g_next_self]

theorem alt_last (s:A) : (altRow O L hL t ht s).getLast?=some (.inl s) := by
  unfold altRow
  rw [paired_last,O.last,O.left]
  rfl

theorem alt_BA (s a b:A) :
    (Sum.inr b,Sum.inl a) ∈ chain (altRow O L hL t ht s) ↔ L (O.prev a) (t b)=L s (t s) := by
  unfold altRow
  rw [arcBA]
  simp [O.full,g_iff O L hL t ht]

theorem alt_AB (s a b:A) :
    (Sum.inl a,Sum.inr b) ∈ chain (altRow O L hL t ht s) ↔ a≠s ∧ L a (t b)=L s (t s) := by
  unfold altRow
  rw [arcAB]
  constructor
  · intro ⟨c,h,j⟩
    obtain ⟨h1,h2⟩ := (O.arcs (O.next s) a c).1 h
    rw [O.left] at h1
    subst c
    have H := (g_iff O L hL t ht s (O.next a) b).1 j
    rw [O.left] at H
    exact ⟨h1,H⟩
  · intro ⟨h1,h2⟩
    refine ⟨O.next a,(O.arcs (O.next s) a (O.next a)).2 ⟨?_,rfl⟩,?_⟩
    · simpa [O.left] using h1
    · exact (g_iff O L hL t ht s (O.next a) b).2 (by rw [O.left,h2])

include hc in
theorem ba_cover (a b:A) : UniquePred (fun s => (Sum.inr a,Sum.inl b) ∈ chain (altRow O L hL t ht s)) := by
  obtain ⟨s,hs⟩ := hc.2 (L (O.prev b) (t a))
  refine ⟨s,(alt_BA O L hL t ht s b a).2 hs.symm,?_⟩
  intro x hx
  exact hc.1 (((alt_BA O L hL t ht x b a).1 hx).symm.trans hs.symm)

include hc in
theorem ab_cover (a b:A) (hne:a≠b) : UniquePred (fun s => (Sum.inl a,Sum.inr b) ∈ chain (altRow O L hL t ht s)) := by
  obtain ⟨s,hs⟩ := hc.2 (L a (t b))
  have hne' : a≠s := by
    intro H
    subst s
    exact hne (ht.1 ((hL.1 a).1 hs))
  refine ⟨s,(alt_AB O L hL t ht s a b).2 ⟨hne',hs.symm⟩,?_⟩
  intro x hx
  exact hc.1 (((alt_AB O L hL t ht x a b).1 hx).2.symm.trans hs.symm)

include hc in
theorem no_match (a s:A) : (Sum.inl a,Sum.inr a) ∉ chain (altRow O L hL t ht s) := by
  intro h
  obtain ⟨h1,h2⟩ := (alt_AB O L hL t ht s a a).1 h
  exact h1 (hc.1 h2)

noncomputable def build : AlternatingRows A where
  row := altRow O L hL t ht
  start_eq := alt_head O L hL t ht
  finish_eq := alt_last O L hL t ht
  nodup := fun s=>PairedRows.nodup _ (g_bij O L hL t ht s).1 _ (O.nodup _)
  full := fun s=>PairedRows.full _ (g_bij O L hL t ht s).2 _ (O.full _)
  noAA := fun a b _s=>PairedRows.noAA _ a b _
  noBB := fun a b _s=>PairedRows.noBB _ a b _
  noMatch := no_match O L hL t ht hc
  coverAB := ab_cover O L hL t ht hc
  coverBA := ba_cover O L hL t ht hc

end BuildAlternating


/-! Module CyclicOrder -/


namespace CyclicOrder
open CyclicLatin LatinProlong CycleSplice BuildAlternating

theorem nodup_ofFn {A : Type} {n : Nat} (f : Fin n  →  A) (hf : Function.Injective f) :
    (List.ofFn f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.nodup_cons]
    refine ⟨?_,ih (fun i=>f i.succ) (fun i j h=>Fin.ext (by have he:=hf h; exact Nat.succ.inj (congrArg Fin.val he)))⟩
    · intro h
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
      have H := congrArg Fin.val (hf hi)
      simp at H

-- Adjacent-list membership is characterised exactly by the index of the pair.
theorem chain_get {A : Type} (l : List A) (a b : A) :
    (a,b) ∈ chain l ↔ ∃ i, ∃ h : i+1 < l.length,
      l[i]'(by omega) = a ∧ l[i+1]=b := by
  induction l with
  | nil => simp [chain]
  | cons x l ih =>
    cases l with
    | nil => simp [chain]
    | cons y l =>
      have E : chain (x::y::l) = (x,y)::chain (y::l) := rfl
      rw [E,List.mem_cons]
      constructor
      · intro h
        rcases h with h|h
        · exact ⟨0,by simp,by simpa using (congrArg Prod.fst h).symm,by simpa using (congrArg Prod.snd h).symm⟩
        · obtain ⟨i,hi,h1,h2⟩ := ih.mp h
          refine ⟨i+1,by simp at hi ⊢; omega,?_,?_⟩
          · simpa using h1
          · simpa [Nat.add_assoc] using h2
      · intro ⟨i,hi,h1,h2⟩
        cases i with
        | zero =>
          left; simp at h1 h2; exact Prod.ext h1.symm h2.symm
        | succ i =>
          right
          apply ih.mpr
          exact ⟨i,by simp at hi ⊢; omega,by simpa using h1,by simpa [Nat.succ_eq_add_one,Nat.add_assoc] using h2⟩

def one (m : Nat) (hm : 1 < m) : Fin m := ⟨1,hm⟩
def zero (m : Nat) (hm : 1 < m) : Fin m := ⟨0,by omega⟩
def last (m : Nat) (hm : 1 < m) : Fin m := ⟨m-1,by omega⟩
def next {m : Nat} (hm : 1 < m) (a : Fin m) := a+one m hm
def prev {m : Nat} (hm : 1 < m) (a : Fin m) := a-one m hm
def row {m : Nat} (a : Fin m) : List (Fin m) := List.ofFn (fun r=>a+r)

theorem prev_next {m : Nat} (hm : 1 < m) (a : Fin m) : prev hm (next hm a)=a :=
  add_sub_right a (one m hm)

theorem next_prev {m : Nat} (hm : 1 < m) (a : Fin m) : next hm (prev hm a)=a :=
  sub_add_right a (one m hm)

theorem add_last {m : Nat} (hm : 1 < m) (a : Fin m) : a+last m hm=prev hm a := by
  apply Fin.ext
  simp [Fin.val_add,Fin.val_sub,last,prev,one,Nat.add_comm]

theorem add_zero {m : Nat} (hm : 1 < m) (a : Fin m) : a+zero m hm=a := by
  apply Fin.ext
  simp [Fin.val_add,zero,Nat.mod_eq_of_lt a.isLt]

theorem fin_succ_add {m : Nat} (hm : 1 < m) (i : Nat) (hi:i+1 < m) :
    (⟨i,by omega⟩ : Fin m)+one m hm=⟨i+1,hi⟩ := by
  apply Fin.ext
  simp [Fin.val_add,one,Nat.mod_eq_of_lt hi]

theorem row_head {m : Nat} (hm : 1 < m) (a : Fin m) : (row a).head?=some a := by
  rw [List.head?_eq_getElem?,row,List.getElem?_ofFn,dif_pos (by omega : 0 < m)]
  exact congrArg some (add_zero hm a)

theorem row_last {m : Nat} (hm : 1 < m) (a : Fin m) : (row a).getLast?=some (prev hm a) := by
  rw [List.getLast?_eq_getElem?,row,List.length_ofFn,List.getElem?_ofFn,dif_pos (by omega : m-1 < m)]
  exact congrArg some (add_last hm a)

theorem row_nodup {m : Nat} (a : Fin m) : (row a).Nodup :=
  nodup_ofFn _ (latin_add_row a).1

theorem row_full {m : Nat} (a b : Fin m) : b∈row a :=
  List.mem_ofFn.mpr ((latin_add_row a).2 b)

theorem row_get {m : Nat} (s : Fin m) (i : Nat) (hi : i < m) :
    (row s)[i]'(by simpa [row] using hi) = s+⟨i,hi⟩ := by
  unfold row
  rw [List.getElem_ofFn]

theorem row_arcs {m : Nat} (hm : 1 < m) (s a b : Fin m) :
    (a,b)∈chain (row s) ↔ a≠prev hm s ∧ b=next hm a := by
  rw [chain_get]
  constructor
  · intro ⟨i,hi,h1,h2⟩
    have hi' : i+1 < m := by simpa [row] using hi
    rw [row_get s i (by omega : i < m)] at h1
    rw [row_get s (i+1) hi'] at h2
    refine ⟨?_,?_⟩
    · intro he
      have h := (latin_add_row s).1 (h1.trans (he.trans (add_last hm s).symm))
      have H := congrArg Fin.val h
      simp [last] at H
      omega
    · rw [←h1,←h2,next,add_assoc,fin_succ_add hm i hi']
  · intro ⟨h1,h2⟩
    obtain ⟨r,hr⟩ := (latin_add_row s).2 a
    have hn : r.val+1 < m := by
      by_cases H : r.val+1 < m
      · exact H
      · exfalso
        have h : r.val=m-1 := by have H0:=r.isLt; omega
        have he : r=last m hm := Fin.ext h
        exact h1 (hr.symm.trans (he ▸ add_last hm s))
    refine ⟨r.val,by simpa [row] using hn,?_,?_⟩
    · rw [row_get s r.val r.isLt]
      exact hr
    · change s+r = a at hr
      rw [row_get s (r.val+1) hn,←fin_succ_add hm r.val hn,←add_assoc]
      change s+r+one m hm = b
      rw [hr]
      exact h2.symm

def build (m : Nat) (hm : 1 < m) : BuildAlternating.CyclicOrder (Fin m) where
  next := next hm
  prev := prev hm
  left := prev_next hm
  right := next_prev hm
  row := row
  head := row_head hm
  last := row_last hm
  nodup := row_nodup
  full := row_full
  arcs := row_arcs hm

end CyclicOrder


/-! Module IsoCore -/


namespace IsoCore
open LatinProlong PathDouble CycleSplice

structure Iso (A B : Type) where
  forward : A → B
  inv : B → A
  left : ∀ a, inv (forward a)=a
  right : ∀ b, forward (inv b)=b

theorem toBij {A B : Type} (e : Iso A B) : Bij e.forward := by
  refine ⟨?_,?_⟩
  · intro a b h
    rw [←e.left a,←e.left b,h]
  · intro b
    exact ⟨e.inv b,e.right b⟩

def isoSymm {A B : Type} (e : Iso A B) : Iso B A :=
  ⟨e.inv,e.forward,e.right,e.left⟩

theorem invBij {A B : Type} (e : Iso A B) : Bij e.inv := toBij (isoSymm e)

def compose {A B C : Type} (e : Iso A B) (f : Iso B C) : Iso A C where
  forward a := f.forward (e.forward a)
  inv c := e.inv (f.inv c)
  left a := by rw [f.left,e.left]
  right c := by rw [e.right,f.right]

noncomputable def ofBij {A B : Type} (f : A → B) (hf : Bij f) : Iso A B where
  forward := f
  inv b := Classical.choose (hf.2 b)
  left a := hf.1 (Classical.choose_spec (hf.2 (f a)))
  right b := Classical.choose_spec (hf.2 b)

def conj {A B : Type} (e : Iso A B) (f : A → A) (b:B) : B := e.forward (f (e.inv b))

theorem conjBij {A B : Type} (e : Iso A B) (f : A → A) (hf : Bij f) : Bij (conj e f) :=
  comp_bij (fun b => f (e.inv b)) e.forward (comp_bij e.inv f (invBij e) hf) (toBij e)

def relabelRow {A B : Type} (e : Iso A B) (P : System A) (b:B) : List B :=
  (P.row (e.inv b)).map e.forward

theorem relabelArc {A B : Type} (e : Iso A B) (P : System A) (a b c:B) :
    (a,b)∈chain (relabelRow e P c) ↔ (e.inv a,e.inv b)∈chain (P.row (e.inv c)) := by
  unfold relabelRow
  rw [chain_map]
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hm,he⟩ := List.mem_map.mp h
    have hx : x=e.inv a := by
      have H := congrArg Prod.fst he
      exact (toBij e).1 (H.trans (e.right a).symm)
    have hy : y=e.inv b := by
      have H := congrArg Prod.snd he
      exact (toBij e).1 (H.trans (e.right b).symm)
    rwa [hx,hy] at hm
  · intro h
    exact List.mem_map.mpr ⟨(e.inv a,e.inv b),h,by simp [e.right]⟩

def relabel {A B : Type} (e : Iso A B) (P : System A) : System B where
  row := relabelRow e P
  finish := conj e P.finish
  start_eq := by intro a; simp [relabelRow,List.head?_map,P.start_eq,e.right]
  finish_eq := by intro a; simp [conj,relabelRow,List.getLast?_map,P.finish_eq]
  nodup := fun a=>List.Pairwise.map e.forward (fun _ _ h q=>h ((toBij e).1 q)) (P.nodup (e.inv a))
  full := by
    intro a b
    exact List.mem_map.mpr ⟨e.inv b,P.full (e.inv a) (e.inv b),e.right b⟩
  finish_bij := conjBij e _ P.finish_bij
  cover := by
    intro a b h
    have hne : e.inv a ≠ e.inv b := fun he => h ((invBij e).1 he)
    obtain ⟨c,hc,hu⟩ := unique_comp _ e.inv (P.cover _ _ hne) (invBij e)
    exact ⟨c,(relabelArc e P a b c).2 hc,fun d hd=>hu d ((relabelArc e P a b d).1 hd)⟩

def transportLatin {A B : Type} (e : Iso A B) (L : A → A → A) (a b:B) : B :=
  e.forward (L (e.inv a) (e.inv b))

theorem transportLatin_valid {A B : Type} (e : Iso A B) (L:A → A → A) (hL:Latin L) :
    Latin (transportLatin e L) := by
  refine ⟨?_,?_⟩
  · intro a
    exact comp_bij (fun b => L (e.inv a) (e.inv b)) e.forward (comp_bij e.inv (L (e.inv a)) (invBij e) (hL.1 (e.inv a))) (toBij e)
  · intro b
    exact comp_bij (fun a => L (e.inv a) (e.inv b)) e.forward (comp_bij e.inv (fun a=>L a (e.inv b)) (invBij e) (hL.2 (e.inv b))) (toBij e)

theorem transport_transversal {A B : Type} (e : Iso A B) (L:A → A → A) (t:A → A)
    (ht : Bij (fun a=>L a (t a))) : Bij (fun b=>transportLatin e L b (conj e t b)) := by
  have E : (fun b=>transportLatin e L b (conj e t b)) = conj e (fun a=>L a (t a)) := by
    funext b; simp [transportLatin,conj,e.left]
  rw [E]
  exact conjBij e _ ht

def optionFin (n : Nat) : Iso (Option (Fin n)) (Fin (n+1)) where
  forward a := match a with
    | none => ⟨n,by omega⟩
    | some i => ⟨i.val,by have h:=i.isLt; omega⟩
  inv i := if h:i.val < n then some ⟨i.val,h⟩ else none
  left a := by
    cases a with
    | none => simp
    | some i => simp [i.isLt]
  right i := by
    by_cases h : i.val < n
    · simp [h]
    · simp [h]
      apply Fin.ext
      change n = i.val
      have H:=i.isLt
      omega

def sumFin (n m : Nat) : Iso (Sum (Fin n) (Fin m)) (Fin (n+m)) where
  forward a := match a with
    | .inl i => ⟨i.val,by have h:=i.isLt; omega⟩
    | .inr i => ⟨n+i.val,by have h:=i.isLt; omega⟩
  inv i := if h:i.val < n then .inl ⟨i.val,h⟩ else .inr ⟨i.val-n,by have H:=i.isLt; omega⟩
  left a := by
    cases a with
    | inl i => simp [i.isLt]
    | inr i =>
      have H : ¬ n+i.val < n := by omega
      simp [H]
  right i := by
    by_cases h : i.val < n
    · simp [h]
    · simp [h]
      apply Fin.ext
      change n+(i.val-n)=i.val
      omega

end IsoCore


/-! Module LatinExist -/

namespace LatinExist
open LatinProlong IsoCore

def HaveLatin (A : Type) : Prop :=
  ∃ (L:A → A → A) (t:A → A), Latin L ∧ Bij t ∧ Bij (fun a=>L a (t a))

theorem odd_have (m:Nat) (h:m % 2=1) : HaveLatin (Fin m) := by
  refine ⟨N2Latins.base h,id,N2Latins.base_latin h,⟨fun _ _ H=>H,fun x=>⟨x,rfl⟩⟩,?_⟩
  have E : (fun a=>N2Latins.base h a (id a))=id := by
    funext a; exact CyclicLatin.idempotent_diag h a
  rw [E]
  exact ⟨fun _ _ H=>H,fun x=>⟨x,rfl⟩⟩

theorem transport_have {A B : Type} (e:Iso A B) (h:HaveLatin A) : HaveLatin B := by
  obtain ⟨L,t,hL,ht,hc⟩ := h
  exact ⟨transportLatin e L,conj e t,transportLatin_valid e L hL,conjBij e t ht,
    transport_transversal e L t hc⟩

theorem even_have (n:Nat) (h:n % 2=1) (hn:1 < n) : HaveLatin (Fin (n+1)) := by
  apply transport_have (optionFin n)
  exact ⟨N2Latins.first h,N2Latins.shift hn,N2Latins.first_latin h,
    lift_bij _ (CyclicLatin.latin_add_col _),N2Latins.first_transversal h hn⟩

theorem have_latin (m:Nat) (hm:3 ≤ m) : HaveLatin (Fin m) := by
  by_cases h:m % 2=1
  · exact odd_have m h
  · cases m with
    | zero => omega
    | succ n =>
      apply even_have n
      · omega
      · omega

theorem exists_alternating (m:Nat) (hm:3 ≤ m) : Nonempty (PathDouble.AlternatingRows (Fin m)) := by
  obtain ⟨L,t,hL,ht,hc⟩ := have_latin m hm
  exact ⟨BuildAlternating.build (CyclicOrder.build m (by omega)) L hL t ht hc⟩

end LatinExist


/-! Module IndexedCycle -/


namespace IndexedCycle
open IsoCore BuildAlternating LatinProlong PathDouble CycleSplice

def transportRow {A B:Type} (e:Iso A B) (O:CyclicOrder A) (b:B) :=
  (O.row (e.inv b)).map e.forward

theorem transport_arcs {A B:Type} (e:Iso A B) (O:CyclicOrder A) (s a b:B) :
    (a,b)∈chain (transportRow e O s) ↔ (e.inv a,e.inv b)∈chain (O.row (e.inv s)) := by
  unfold transportRow
  rw [chain_map]
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hm,he⟩ := List.mem_map.mp h
    have hx : x=e.inv a := by
      have H := congrArg Prod.fst he
      exact (toBij e).1 (H.trans (e.right a).symm)
    have hy : y=e.inv b := by
      have H := congrArg Prod.snd he
      exact (toBij e).1 (H.trans (e.right b).symm)
    rwa [hx,hy] at hm
  · intro h
    exact List.mem_map.mpr ⟨(e.inv a,e.inv b),h,by simp [e.right]⟩

def transport {A B:Type} (e:Iso A B) (O:CyclicOrder A) : CyclicOrder B where
  next:=conj e O.next
  prev:=conj e O.prev
  left:=by intro a; simp [conj,e.left,e.right,O.left]
  right:=by intro a; simp [conj,e.left,e.right,O.right]
  row:=transportRow e O
  head:=by intro a; simp [transportRow,List.head?_map,O.head,e.right]
  last:=by intro a; simp [transportRow,List.getLast?_map,O.last,conj]
  nodup:=fun a=>List.Pairwise.map e.forward (fun _ _ h H=>h ((toBij e).1 H)) (O.nodup _)
  full:=by
    intro a b
    exact List.mem_map.mpr ⟨e.inv b,O.full _ _,e.right b⟩
  arcs:=by
    intro s a b
    rw [transport_arcs,O.arcs]
    constructor
    · intro ⟨h1,h2⟩
      refine ⟨?_,?_⟩
      · intro h
        apply h1
        rw [h,conj,e.left]
      · rw [←e.right b,h2]
        rfl
    · intro ⟨h1,h2⟩
      refine ⟨?_,?_⟩
      · intro h
        apply h1
        rw [←e.right a,h]
        rfl
      · rw [h2,conj,e.left]

def indexed {A:Type} (m:Nat) (hm:1 < m) (e:Iso (Fin m) A) : CyclicOrder A :=
  transport e (CyclicOrder.build m hm)

theorem next_index {A:Type} (m:Nat) (hm:1 < m) (e:Iso (Fin m) A) (i:Fin m) :
    (indexed m hm e).next (e.forward i) = e.forward (CyclicOrder.next hm i) := by
  simp [indexed,transport,conj,e.left,CyclicOrder.build]

theorem prev_index {A:Type} (m:Nat) (hm:1 < m) (e:Iso (Fin m) A) (i:Fin m) :
    (indexed m hm e).prev (e.forward i) = e.forward (CyclicOrder.prev hm i) := by
  simp [indexed,transport,conj,e.left,CyclicOrder.build]

theorem next_ne {A:Type} (m:Nat) (hm:1 < m) (e:Iso (Fin m) A) (a:A) :
    (indexed m hm e).next a ≠ a := by
  intro h
  rw [←e.right a,next_index] at h
  have H := (toBij e).1 h
  exact N2Latins.shift_ne hm _ H

end IndexedCycle


/-! Module SystemBridge -/


namespace SystemBridge
open PathDouble IsoCore LatinProlong CycleSplice

def Cyclic {A:Type} (k:Nat) (hk:1 < k) (f:A → A) : Prop :=
  ∃ e:Iso (Fin k) A, ∀ i, f (e.forward i) = e.forward (CyclicOrder.next hk i)

theorem row_length {k:Nat} (P:System (Fin k)) (a:Fin k) : (P.row a).length=k := by
  have H : (P.row a).Perm (List.ofFn (fun i : Fin k=>i)) := by
    apply (List.perm_ext_iff_of_nodup (P.nodup a) (CyclicOrder.nodup_ofFn _ (fun _ _ H=>H))).2
    intro b
    exact ⟨fun _=>List.mem_ofFn.mpr ⟨b,rfl⟩,fun _=>P.full a b⟩
  simpa using H.length_eq

theorem get_inj {A:Type} (l:List A) (nd:l.Nodup) (i j:Nat)
    (hi:i < l.length) (hj:j < l.length) (h:l[i]=l[j]) : i=j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a l ih =>
    have H:=List.nodup_cons.mp nd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_zero,List.getElem_cons_succ] at h
        have hj' : j < l.length := by simp at hj; omega
        exact False.elim (H.1 (h ▸ List.getElem_mem hj'))
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero,List.getElem_cons_succ] at h
        have hi' : i < l.length := by simp at hi; omega
        exact False.elim (H.1 (h ▸ List.getElem_mem hi'))
      | succ j =>
        simp only [List.getElem_cons_succ] at h
        have hi' : i < l.length := by simp at hi; omega
        have hj' : j < l.length := by simp at hj; omega
        exact congrArg Nat.succ (ih H.2 i j hi' hj' h)

def ix {k:Nat} (hk:1 < k) (q:Nat) : Fin k := ⟨q % k,Nat.mod_lt _ (by omega)⟩

def R {k:Nat} (hk:1 < k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k)) (q r:Nat) : Fin k :=
  ((P.row (e.forward (ix hk q)))[r]?).getD (CyclicOrder.zero k hk)

theorem R_get {k:Nat} (hk:1 < k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k))
    (q r:Nat) (hq:q < k) (hr:r < k) :
    R hk P e q r = (P.row (e.forward ⟨q,hq⟩))[r]'(by rw [row_length]; exact hr) := by
  have H : ix hk q=⟨q,hq⟩ := Fin.ext (Nat.mod_eq_of_lt hq)
  unfold R
  rw [H,List.getElem?_eq_getElem (by rw [row_length]; exact hr)]
  rfl

theorem R_row {k:Nat} (hk:1 < k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k))
    (q:Nat) (hq:q < k) (a:Fin k) :
    ∃ r, r < k ∧ R hk P e q r=a ∧ ∀ s, s < k → R hk P e q s=a → s=r := by
  obtain ⟨r,hr,hR⟩ := List.mem_iff_getElem.mp (P.full (e.forward ⟨q,hq⟩) a)
  have hrk : r < k := by simpa [row_length] using hr
  refine ⟨r,hrk,by rw [R_get hk P e q r hq hrk]; exact hR,?_⟩
  intro s hs he
  rw [R_get hk P e q s hq hs] at he
  exact get_inj _ (P.nodup _) s r _ hr (he.trans hR.symm)

theorem R_ne {k:Nat} (hk:1 < k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k)) (q r:Nat)
    (hq:q < k) (hr:r+1 < k) : R hk P e q r ≠ R hk P e q (r+1) := by
  intro h
  rw [R_get hk P e q r hq (by omega),R_get hk P e q (r+1) hq hr] at h
  have H:=get_inj _ (P.nodup _) r (r+1) _ _ h
  omega

theorem R_arc {k:Nat} (hk:1 < k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k)) (q r:Nat)
    (hq:q < k) (hr:r+1 < k) :
    (R hk P e q r,R hk P e q (r+1))∈chain (P.row (e.forward ⟨q,hq⟩)) := by
  apply (CyclicOrder.chain_get _ _ _).2
  refine ⟨r,by simpa [row_length] using hr,?_,?_⟩
  · exact (R_get hk P e q r hq (by omega)).symm
  · exact (R_get hk P e q (r+1) hq hr).symm

theorem R_inj {k:Nat} (hk:1 < k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k))
    (q r q' r':Nat) (hq:q < k) (hq':q' < k) (hr:r+1 < k) (hr':r'+1 < k)
    (h1:R hk P e q r = R hk P e q' r')
    (h2:R hk P e q (r+1) = R hk P e q' (r'+1)) : q=q' ∧ r=r' := by
  have ha := R_arc hk P e q r hq hr
  have hb := R_arc hk P e q' r' hq' hr'
  rw [←h1,←h2] at hb
  obtain ⟨i,hi,H⟩ := P.cover _ _ (R_ne hk P e q r hq hr)
  have E := (H _ ha).trans (H _ hb).symm
  have Hq := congrArg Fin.val ((toBij e).1 E)
  change q=q' at Hq
  subst q'
  refine ⟨rfl,?_⟩
  rw [R_get hk P e q r hq (by omega),R_get hk P e q r' hq' (by omega)] at h1
  exact get_inj _ (P.nodup _) r r' _ _ h1

theorem R_first {k:Nat} (hk:1 < k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k))
    (q:Nat) (hq:q < k) : R hk P e q 0=e.forward ⟨q,hq⟩ := by
  have H := P.start_eq (e.forward ⟨q,hq⟩)
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by rw [row_length]; omega)] at H
  rw [R_get hk P e q 0 hq (by omega)]
  exact Option.some.inj H

theorem R_last {k:Nat} (hk:1 < k) (P:System (Fin k)) (e:Iso (Fin k) (Fin k))
    (q:Nat) (hq:q < k) : R hk P e q (k-1)=P.finish (e.forward ⟨q,hq⟩) := by
  have H := P.finish_eq (e.forward ⟨q,hq⟩)
  rw [List.getLast?_eq_getElem?] at H
  simp only [row_length] at H
  rw [List.getElem?_eq_getElem (by rw [row_length]; omega)] at H
  rw [R_get hk P e q (k-1) hq (by omega)]
  exact Option.some.inj H

theorem cyclic_to_debruijn {k:Nat} (hk:1 < k) (P:System (Fin k))
    (hc:Cyclic k hk P.finish) :
    ∃ w:Nat → Fin k, N2Block.IsDeBruijn 2 k w ∧ ∀ s L (a b:Fin k), L ≤ k^2  → 
      N2Block.occ w a s L ≤ N2Block.occ w b s L+2 := by
  obtain ⟨e,he⟩ := hc
  apply N2Block.order_two_from_cyclic_rows k (by omega) (R hk P e)
    (R_row hk P e) (R_ne hk P e) (R_inj hk P e)
  · intro q hq
    rw [R_last hk P e q hq,R_first hk P e ((q+1) % k) (Nat.mod_lt _ (by omega)),he]
    rfl
  · intro q q' hq hq' h
    rw [R_last hk P e q hq,R_last hk P e q' hq'] at h
    exact congrArg Fin.val ((toBij e).1 (P.finish_bij.1 h))

end SystemBridge


/-! Module CycleCut -/


namespace CycleCut
open CycleSplice

theorem chain_split {A : Type} (a b:A) (l:List A) :
    (a,b)∈chain l ↔ ∃ p q,l=p++a::b::q := by
  induction l with
  | nil => simp [chain]
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [chain,List.not_mem_nil,false_iff]
      intro ⟨p,q,h⟩
      have H := congrArg List.length h
      simp at H
      omega
    | cons y l =>
      rw [show chain (x::y::l)=(x,y)::chain (y::l) from rfl,List.mem_cons]
      constructor
      · intro h
        rcases h with h|h
        · have ha := congrArg Prod.fst h
          have hb := congrArg Prod.snd h
          exact ⟨[],l,by change a=x at ha; change b=y at hb; simp [ha,hb]⟩
        · obtain ⟨p,q,hp⟩ := ih.mp h
          exact ⟨x::p,q,by simp only [List.cons_append]; rw [←hp]⟩
      · intro ⟨p,q,h⟩
        cases p with
        | nil =>
          left
          simp only [List.nil_append,List.cons.injEq] at h
          exact Prod.ext h.1.symm h.2.1.symm
        | cons z p =>
          right
          apply ih.mpr
          simp only [List.cons_append,List.cons.injEq] at h
          exact ⟨p,q,h.2⟩

theorem last_mem {A:Type} (l:List A) (h:l≠[]) : l.getLast h ∈ l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      apply List.mem_cons.mpr
      right
      rw [List.getLast_cons (by simp : b::l≠[])]
      exact ih (by simp)

theorem chain_not_last {A:Type} (l:List A) (hl:l≠[]) (nd:l.Nodup) (b:A) :
    (l.getLast hl,b)∉chain l := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    cases l with
    | nil => simp [chain]
    | cons c l =>
      have hn : c::l≠[] := by simp
      rw [List.getLast_cons hn]
      have H := List.nodup_cons.mp nd
      simp only [chain,List.mem_cons,not_or]
      refine ⟨?_,ih hn H.2⟩
      intro h
      have he := congrArg Prod.fst h
      change (c::l).getLast hn=a at he
      exact H.1 (he ▸ last_mem (c::l) hn)

structure Cut (A:Type) (l:List A) (u v:A) where
  row : List A
  perm : row.Perm l
  start : row.head?=some v
  finish : row.getLast?=some u
  arcs : ∀ (a b:A) (hl:l≠[]), (a,b)∈chain row ↔ (a,b)∈closed l hl ∧ (a,b)≠(u,v)

-- A cycle represented by X++Y cut between X and Y is Y++X.
def rotate_cross {A:Type} (X Y:List A) (hx:X≠[]) (hy:Y≠[])
    (nd:(X++Y).Nodup) : Cut A (X++Y) (X.getLast hx) (Y.head hy) := by
  let u:=X.getLast hx
  let v:=Y.head hy
  have p : (Y++X).Perm (X++Y) := List.perm_append_comm
  have hn : (Y++X)≠[] := by cases Y <;> simp_all
  have nd' := p.nodup_iff.mpr nd
  refine ⟨Y++X,p,?_,?_,?_⟩
  · rw [List.head?_append,List.head?_eq_some_head hy]
    rfl
  · rw [List.getLast?_append,List.getLast?_eq_some_getLast hx]
    rfl
  · intro a b hl
    have H : (u,v)∉chain (Y++X) := by
      have h:=chain_not_last (Y++X) hn nd' v
      rw [List.getLast_append_right hx] at h
      exact h
    have E : (a,b)∈closed (X++Y) hl ↔ (a,b)∈chain (Y++X) ∨ (a,b)=(u,v) := by
      rw [two_cycle_join X Y hx hy hl,chain_append Y X hy hx]
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · intro h
        rcases h with ((h|h)|h)|h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
      · intro h
        rcases h with ((h|h)|h)|h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
    rw [E]
    constructor
    · intro h
      refine ⟨Or.inl h,?_⟩
      intro he
      exact H (he ▸ h)
    · intro ⟨h,hne⟩
      exact h.elim id (fun he=>False.elim (hne he))

theorem cut_at {A:Type} (l:List A) (hl:l≠[]) (nd:l.Nodup) (u v:A)
    (h:(u,v)∈closed l hl) : Nonempty (Cut A l u v) := by
  unfold closed at h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨p,q,hpq⟩ := (chain_split u v l).mp h
    have hx : p++[u]≠[] := by simp
    have hy : v::q≠[] := by simp
    have he : l=(p++[u])++v::q := by simp [hpq,List.append_assoc]
    rw [he] at nd ⊢
    have H := rotate_cross (p++[u]) (v::q) hx hy nd
    have hu : (p++[u]).getLast hx=u := by
      have H := List.getLast?_eq_some_getLast hx
      rw [List.getLast?_concat] at H
      exact (Option.some.inj H).symm
    have hv : (v::q).head hy=v := by rfl
    rw [hu,hv] at H
    exact ⟨H⟩
  · have he := List.mem_singleton.mp h
    have hu : u=l.getLast hl := congrArg Prod.fst he
    have hv : v=l.head hl := congrArg Prod.snd he
    refine ⟨⟨l,.refl l,?_,?_,?_⟩⟩
    · rw [hv,List.head?_eq_some_head hl]
    · rw [hu,List.getLast?_eq_some_getLast hl]
    · intro a b hn
      unfold closed
      simp only [List.mem_append,List.mem_singleton]
      have H : (u,v)∉chain l := by
        rw [hu]
        exact chain_not_last l hl nd v
      rw [←hu,←hv]
      constructor
      · intro h
        exact ⟨Or.inl h,fun e=>H (e ▸ h)⟩
      · intro ⟨h,ne⟩
        exact h.elim id (fun e=>False.elim (ne e))

end CycleCut


/-! Module Augment -/

namespace Augment
open PathDouble CycleSplice CycleCut

def aug {A:Type} (P:System A) (a:A) : List (Option A) :=
  none::(P.row a).map some

theorem aug_nonempty {A:Type} (P:System A) (a:A) : aug P a≠[] := by simp [aug]

theorem aug_nodup {A:Type} (P:System A) (a:A) : (aug P a).Nodup := by
  rw [aug,List.nodup_cons]
  refine ⟨by simp [List.mem_map],?_⟩
  exact List.Pairwise.map some (fun a b h e=>h (Option.some.inj e)) (P.nodup a)

theorem aug_full {A:Type} (P:System A) (a:A) (b:Option A) : b∈aug P a := by
  cases b with
  | none => simp [aug]
  | some b => simp [aug,P.full a b]

def edges {A:Type} (P:System A) (a:A) : List (Option A × Option A) :=
  closed (aug P a) (aug_nonempty P a)

theorem aug_edges {A:Type} (P:System A) (a:A) :
    edges P a = [(none,some a)] ++
      (chain (P.row a)).map (fun p=>(some p.1,some p.2)) ++
      [(some (P.finish a),none)] := by
  have hp : (P.row a).map some ≠ [] := by
    intro h
    have H := congrArg List.head? h
    rw [List.head?_map,P.start_eq] at H
    simp at H
  have he : aug P a = [none]++(P.row a).map some := rfl
  unfold edges
  change closed ([none]++(P.row a).map some) (by simp) = _
  rw [two_cycle_join [none] ((P.row a).map some) (by simp) hp]
  have H := List.head?_eq_some_head hp
  rw [List.head?_map,P.start_eq] at H
  have J := List.getLast?_eq_some_getLast hp
  rw [List.getLast?_map,P.finish_eq] at J
  rw [←Option.some.inj H,←Option.some.inj J,chain_map]
  rfl

theorem edge_none_some {A:Type} (P:System A) (a i:A) :
    (none,some a)∈edges P i ↔ a=i := by
  rw [aug_edges]
  simp [List.mem_map]

theorem edge_some_none {A:Type} (P:System A) (a i:A) :
    (some a,none)∈edges P i ↔ a=P.finish i := by
  rw [aug_edges]
  simp [List.mem_map]

theorem edge_some_some {A:Type} (P:System A) (a b i:A) :
    (some a,some b)∈edges P i ↔ (a,b)∈chain (P.row i) := by
  rw [aug_edges]
  simp [List.mem_map]

theorem edge_cover {A:Type} (P:System A) (a b:Option A) (h:a≠b) :
    UniquePred (fun i=>(a,b)∈edges P i) := by
  cases a with
  | none =>
    cases b with
    | none => exact False.elim (h rfl)
    | some b =>
      exact ⟨b,(edge_none_some P b b).2 rfl,fun i hi=>((edge_none_some P b i).1 hi).symm⟩
  | some a =>
    cases b with
    | none =>
      obtain ⟨i,hi⟩ := P.finish_bij.2 a
      refine ⟨i,(edge_some_none P a i).2 hi.symm,?_⟩
      intro j hj
      exact P.finish_bij.1 (((edge_some_none P a j).1 hj).symm.trans hi.symm)
    | some b =>
      obtain ⟨i,hi,hu⟩ := P.cover a b (fun h1=>h (congrArg some h1))
      exact ⟨i,(edge_some_some P a b i).2 hi,fun j hj=>hu j ((edge_some_some P a b j).1 hj)⟩

end Augment

/-! Module RainbowCut -/

namespace RainbowCut
open CycleSplice CycleCut Augment BuildAlternating PathDouble LatinProlong

variable {A:Type} (P:System A) (O:CyclicOrder (Option A))
variable (hne:∀ x, O.next x≠x)
variable (rain:∀ i, UniquePred (fun u=>u≠O.prev none ∧ (u,O.next u)∈edges P i))

include hne in
theorem distinct_cut (a:A) : O.prev (some a) ≠ some a := by
  intro h
  have H:=O.right (some a)
  rw [h] at H
  exact hne _ H

noncomputable def color (a:A) : A :=
  Classical.choose (edge_cover P (O.prev (some a)) (some a) (distinct_cut O hne a))

theorem color_spec (a:A) : (O.prev (some a),some a)∈edges P (color P O hne a) :=
  (Classical.choose_spec (edge_cover P (O.prev (some a)) (some a) (distinct_cut O hne a))).1

theorem color_unique (a i:A) (h:(O.prev (some a),some a)∈edges P i) :
    i=color P O hne a :=
  (Classical.choose_spec (edge_cover P (O.prev (some a)) (some a) (distinct_cut O hne a))).2 i h

theorem prev_some_ne (a:A) : O.prev (some a) ≠ O.prev none := by
  intro h
  have H := congrArg O.next h
  rw [O.right,O.right] at H
  cases H

include rain in
theorem color_inj : Function.Injective (color P O hne) := by
  intro a b h
  obtain ⟨u,hu,H⟩ := rain (color P O hne a)
  have h1 := H (O.prev (some a)) ⟨prev_some_ne O a,by rw [O.right]; exact color_spec P O hne a⟩
  have h2 := H (O.prev (some b)) ⟨prev_some_ne O b,by rw [O.right,h]; exact color_spec P O hne b⟩
  have Eq := congrArg O.next (h1.trans h2.symm)
  rw [O.right,O.right] at Eq
  exact Option.some.inj Eq

include rain in
theorem color_surj : Function.Surjective (color P O hne) := by
  intro i
  obtain ⟨u,⟨hu,he⟩,H⟩ := rain i
  cases Hn : O.next u with
  | none =>
    have H1 := O.left u
    rw [Hn] at H1
    exact False.elim (hu H1.symm)
  | some a =>
    have H1 := O.left u
    rw [Hn] at H1
    rw [Hn,←H1] at he
    exact ⟨a,(color_unique P O hne a i he).symm⟩

noncomputable def cutFor (a:A) :
    Cut (Option A) (aug P (color P O hne a)) (O.prev (some a)) (some a) :=
  Classical.choice (cut_at _ (aug_nonempty _ _) (aug_nodup _ _) _ _
    (color_spec P O hne a))

noncomputable def newRow : Option A  →  List (Option A)
  | none => O.row none
  | some a => (cutFor P O hne a).row

theorem new_start (a:Option A) : (newRow P O hne a).head?=some a := by
  cases a with
  | none => exact O.head none
  | some a => exact (cutFor P O hne a).start

theorem new_end (a:Option A) : (newRow P O hne a).getLast?=some (O.prev a) := by
  cases a with
  | none => exact O.last none
  | some a => exact (cutFor P O hne a).finish

theorem new_nodup (a:Option A) : (newRow P O hne a).Nodup := by
  cases a with
  | none => exact O.nodup none
  | some a => exact (cutFor P O hne a).perm.nodup_iff.mpr (aug_nodup _ _)

theorem new_full (a b:Option A) : b∈newRow P O hne a := by
  cases a with
  | none => exact O.full none b
  | some a => exact (cutFor P O hne a).perm.mem_iff.mpr (aug_full _ _ _)

theorem cut_arcs (s:A) (a b:Option A) :
    (a,b)∈chain (newRow P O hne (some s)) ↔
      (a,b)∈edges P (color P O hne s) ∧ (a,b)≠(O.prev (some s),some s) :=
  (cutFor P O hne s).arcs a b (aug_nonempty _ _)

theorem prev_bij : Bij O.prev := by
  refine ⟨?_,?_⟩
  · intro a b h
    rw [←O.right a,←O.right b,h]
  · intro a
    exact ⟨O.next a,O.left a⟩

include rain in
theorem new_cover (a b:Option A) (h:a≠b) :
    UniquePred (fun i=>(a,b)∈chain (newRow P O hne i)) := by
  by_cases hb : (a,b)∈chain (O.row none)
  · refine ⟨none,hb,?_⟩
    intro z hz
    cases z with
    | none => rfl
    | some s =>
      obtain ⟨ha,hb⟩ := (O.arcs none a b).1 hb
      obtain ⟨he,hne'⟩ := (cut_arcs P O hne s a b).1 hz
      obtain ⟨u,hu,H⟩ := rain (color P O hne s)
      have h1 := H a ⟨ha,by rw [←hb]; exact he⟩
      have h2 := H (O.prev (some s)) ⟨prev_some_ne O s,by rw [O.right]; exact color_spec P O hne s⟩
      have ha' := h1.trans h2.symm
      rw [ha',O.right] at hb
      exact False.elim (hne' (Prod.ext ha' hb))
  · obtain ⟨i,hi,hu⟩ := edge_cover P a b h
    obtain ⟨s,hs⟩ := color_surj P O hne rain i
    have hcut : (a,b)≠(O.prev (some s),some s) := by
      intro he
      have H1:=congrArg Prod.fst he
      have H2:=congrArg Prod.snd he
      change a=O.prev (some s) at H1
      change b=some s at H2
      apply hb
      apply (O.arcs none a b).2
      rw [H1,H2,O.right]
      exact ⟨prev_some_ne O s,rfl⟩
    refine ⟨some s,(cut_arcs P O hne s a b).2 ⟨by rw [hs]; exact hi,hcut⟩,?_⟩
    intro z hz
    cases z with
    | none => exact False.elim (hb hz)
    | some z =>
      have h := hu (color P O hne z) ((cut_arcs P O hne z a b).1 hz).1
      exact congrArg some (color_inj P O hne rain (h.trans hs.symm))

noncomputable def build : System (Option A) where
  row:=newRow P O hne
  finish:=O.prev
  start_eq:=new_start P O hne
  finish_eq:=new_end P O hne
  nodup:=new_nodup P O hne
  full:=new_full P O hne
  finish_bij:=prev_bij O
  cover:=new_cover P O hne rain

end RainbowCut


/-! Module ReverseSystem -/


namespace ReverseSystem
open PathDouble IsoCore LatinProlong CycleSplice CycleCut

theorem reverse_perm {A:Type} (l:List A): l.reverse.Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    rw [List.reverse_cons]
    exact (List.perm_append_comm (l₁:=l.reverse) (l₂:=[a])).trans (List.Perm.cons a ih)

theorem reverse_chain {A:Type} (l:List A) (a b:A) :
    (a,b)∈chain l.reverse ↔ (b,a)∈chain l := by
  rw [chain_split,chain_split]
  constructor
  · intro ⟨p,q,h⟩
    refine ⟨q.reverse,p.reverse,?_⟩
    have H:=congrArg List.reverse h
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using H
  · intro ⟨p,q,h⟩
    refine ⟨q.reverse,p.reverse,?_⟩
    rw [h]
    simp [List.reverse_append,List.reverse_cons,List.append_assoc]

noncomputable def revRow {A:Type} (P:System A) (a:A) : List A :=
  (P.row ((ofBij P.finish P.finish_bij).inv a)).reverse

noncomputable def reverse {A:Type} (P:System A) : System A where
  row:=revRow P
  finish:=(ofBij P.finish P.finish_bij).inv
  start_eq:=by
    intro a
    simp [revRow,List.head?_reverse,P.finish_eq]
    exact (ofBij P.finish P.finish_bij).right a
  finish_eq:=by intro a; simp [revRow,List.getLast?_reverse,P.start_eq]
  nodup:=fun a=>(reverse_perm _).nodup_iff.mpr (P.nodup _)
  full:=fun a b=>(reverse_perm _).mem_iff.mpr (P.full _ b)
  finish_bij:=invBij (ofBij P.finish P.finish_bij)
  cover:=by
    intro a b h
    obtain ⟨i,hi,hu⟩:=unique_comp _ (ofBij P.finish P.finish_bij).inv (P.cover b a (Ne.symm h))
      (invBij (ofBij P.finish P.finish_bij))
    exact ⟨i,(reverse_chain _ a b).2 hi,fun j hj=>hu j ((reverse_chain _ a b).1 hj)⟩

theorem reversed_arc {A:Type} (P:System A) (a u v:A)
    (h:(u,v)∈chain (P.row a)) :
    (v,u)∈chain ((reverse P).row (P.finish a)) := by
  change (v,u)∈chain ((P.row ((ofBij P.finish P.finish_bij).inv (P.finish a))).reverse)
  have E:(ofBij P.finish P.finish_bij).inv (P.finish a)=a := (ofBij P.finish P.finish_bij).left a
  rw [E,reverse_chain]
  exact h

theorem exists_last_arc {m:Nat} (hm:1 < m) (P:System (Fin m)) (i:Fin m) :
    ∃ u,u≠P.finish i ∧ (u,P.finish i)∈chain (P.row i) := by
  have len:=SystemBridge.row_length P i
  have h1:m-2+1 < (P.row i).length := by omega
  let u:=(P.row i)[m-2]'(by omega)
  have H:=P.finish_eq i
  rw [List.getLast?_eq_getElem?] at H
  have h2 : (P.row i).length-1 < (P.row i).length := by omega
  rw [List.getElem?_eq_getElem h2] at H
  have H1 := Option.some.inj H
  have HE : m-2+1=(P.row i).length-1:=by omega
  have e : (P.row i)[m-2+1]=P.finish i := by
    have HH : (P.row i)[m-2+1]? = some (P.finish i) := by
      rw [HE,List.getElem?_eq_getElem h2]
      exact H
    rw [List.getElem?_eq_getElem h1] at HH
    exact Option.some.inj HH
  refine ⟨u,?_,?_⟩
  · intro he
    have h := SystemBridge.get_inj _ (P.nodup i) (m-2) (m-2+1) (by omega) h1 (he.trans e.symm)
    omega
  · exact (CyclicOrder.chain_get _ _ _).2 ⟨m-2,h1,rfl,e⟩

def swapIso {A:Type} [DecidableEq A] (a b:A) : Iso A A where
  forward:=N2SecondTrans.swapVal a b
  inv:=N2SecondTrans.swapVal a b
  left:=N2SecondTrans.swap_involutive a b
  right:=N2SecondTrans.swap_involutive a b

theorem swap_to_left {A:Type} [DecidableEq A] (a b:A) :
    (swapIso a b).forward a=b := by simp [swapIso,N2SecondTrans.swapVal]

theorem swap_to_right {A:Type} [DecidableEq A] (a b:A) :
    (swapIso a b).forward b=a := by
  by_cases h:a=b
  · subst b; simp [swapIso,N2SecondTrans.swapVal]
  · simp [swapIso,N2SecondTrans.swapVal,Ne.symm h]

theorem normalized {m:Nat} (hm:1 < m) (P:System (Fin m)) :
    ∃ (Q:System (Fin m)) (i:Fin m), Q.finish i=CyclicOrder.one m hm ∧
      (CyclicOrder.zero m hm,CyclicOrder.one m hm)∈chain (Q.row i) := by
  let i:=CyclicOrder.zero m hm
  obtain ⟨u,hne,hE⟩:=exists_last_arc hm P i
  let v:=P.finish i
  let e:=swapIso u (CyclicOrder.zero m hm)
  have h0 : e.forward u=CyclicOrder.zero m hm:=swap_to_left u _
  have hv : e.forward v≠CyclicOrder.zero m hm := by
    intro h
    exact hne ((toBij e).1 (h0.trans h.symm))
  let d:=swapIso (e.forward v) (CyclicOrder.one m hm)
  let E:=compose e d
  have H0:E.forward u=CyclicOrder.zero m hm := by
    change d.forward (e.forward u)=_
    rw [h0]
    have Hne : CyclicOrder.zero m hm ≠ CyclicOrder.one m hm := by intro h; have H:=congrArg Fin.val h; contradiction
    simp [d,swapIso,N2SecondTrans.swapVal,Ne.symm hv,Hne]
  have H1:E.forward v=CyclicOrder.one m hm:=swap_to_left _ _
  let Q:=relabel E P
  refine ⟨Q,E.forward i,?_,?_⟩
  · change E.forward (P.finish (E.inv (E.forward i)))=_
    rw [E.left]
    exact H1
  · apply (relabelArc E P _ _ _).2
    rw [←H0,←H1,E.left,E.left,E.left]
    exact hE

end ReverseSystem


/-! Module RainbowOrder -/


namespace RainbowOrder
open IsoCore BuildAlternating LatinProlong CycleSplice

abbrev V (m:Nat) := Option (Sum (Fin m) (Fin m))
def Akey {m:Nat} (a:Fin m) : V m := some (.inl a)
def Bkey {m:Nat} (a:Fin m) : V m := some (.inr a)

def rankNat (m:Nat) : V m → Nat
  | none => 0
  | some (.inl a) => if a.val=0 then 2*m-1 else if a.val=1 then 2*m else 2*a.val-1
  | some (.inr a) => if a.val=0 then 1 else 2*a.val

theorem rank_bound (m:Nat) (hm:2 < m) (a:V m) : rankNat m a < 2*m+1 := by
  cases a with
  | none => simp [rankNat]
  | some a =>
    cases a with
    | inl a =>
      have H:=a.isLt
      simp only [rankNat]
      split
      · omega
      · split <;> omega
    | inr a =>
      have H:=a.isLt
      simp only [rankNat]
      split <;> omega

theorem rank_inj (m:Nat) (hm:2 < m) : Function.Injective (rankNat m) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      cases b with
      | inl b =>
        have Hb:=b.isLt
        simp only [rankNat] at h
        split at h
        · omega
        · split at h <;> omega
      | inr b =>
        have Hb:=b.isLt
        simp only [rankNat] at h
        split at h <;> omega
  | some a =>
    cases b with
    | none =>
      cases a with
      | inl a =>
        have Ha:=a.isLt
        simp only [rankNat] at h
        split at h
        · omega
        · split at h <;> omega
      | inr a =>
        have Ha:=a.isLt
        simp only [rankNat] at h
        split at h <;> omega
    | some b =>
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          have Ha:=a.isLt
          have Hb:=b.isLt
          congr
          apply Fin.ext
          simp only [rankNat] at h
          split at h <;> split at h <;> try split at h <;> try split at h
          all_goals omega
        | inr b =>
          have Ha:=a.isLt
          have Hb:=b.isLt
          simp only [rankNat] at h
          split at h <;> split at h <;> try split at h
          all_goals omega
      | inr a =>
        cases b with
        | inl b =>
          have Ha:=a.isLt
          have Hb:=b.isLt
          simp only [rankNat] at h
          split at h <;> split at h <;> try split at h
          all_goals omega
        | inr b =>
          have Ha:=a.isLt
          have Hb:=b.isLt
          congr
          apply Fin.ext
          simp only [rankNat] at h
          split at h <;> split at h <;> omega

def rank (m:Nat) (hm:2 < m) (a:V m) : Fin (2*m+1) := ⟨rankNat m a,rank_bound m hm a⟩

theorem rank_bij (m:Nat) (hm:2 < m) : Bij (rank m hm) := by
  refine ⟨fun a b h=>rank_inj m hm (congrArg Fin.val h),?_⟩
  intro i
  have hi:=i.isLt
  by_cases h0:i.val=0
  · exact ⟨none,Fin.ext h0.symm⟩
  · by_cases h1:i.val=1
    · refine ⟨Bkey (⟨0,by omega⟩:Fin m),Fin.ext ?_⟩
      simp [rank,rankNat,Bkey,h1]
    · by_cases ha:i.val=2*m-1
      · refine ⟨Akey (⟨0,by omega⟩:Fin m),Fin.ext ?_⟩
        simp [rank,rankNat,Akey,ha]
      · by_cases hb:i.val=2*m
        · refine ⟨Akey (⟨1,by omega⟩:Fin m),Fin.ext ?_⟩
          simp [rank,rankNat,Akey,hb]
        · by_cases he:i.val % 2=0
          · let a:Fin m:=⟨i.val/2,by omega⟩
            refine ⟨Bkey a,Fin.ext ?_⟩
            have hn:a.val≠0:=by simp [a]; omega
            simp [rank,rankNat,Bkey,hn,a]
            omega
          · let a:Fin m:=⟨(i.val+1)/2,by omega⟩
            refine ⟨Akey a,Fin.ext ?_⟩
            have hn:a.val≠0:=by change (i.val+1)/2≠0; omega
            have hn1:a.val≠1:=by change (i.val+1)/2≠1; omega
            simp [rank,rankNat,Akey,hn,hn1,a]
            omega

noncomputable def enum (m:Nat) (hm:2 < m) : Iso (Fin (2*m+1)) (V m) :=
  isoSymm (ofBij (rank m hm) (rank_bij m hm))

noncomputable def order (m:Nat) (hm:2 < m) : CyclicOrder (V m) :=
  IndexedCycle.indexed (2*m+1) (by omega) (enum m hm)

theorem rank_next (m:Nat) (hm:2 < m) (x:V m) :
    rankNat m ((order m hm).next x)=(rankNat m x+1) % (2*m+1) := by
  let e:=enum m hm
  have H:=IndexedCycle.next_index (2*m+1) (by omega) e (e.inv x)
  rw [e.right] at H
  have E : rank m hm ((order m hm).next x) = CyclicOrder.next (by omega : 1 < 2*m+1) (rank m hm x) := by
    change e.inv ((order m hm).next x)=_
    change (order m hm).next x=e.forward (CyclicOrder.next (by omega : 1 < 2*m+1) (e.inv x)) at H
    rw [H,e.left]
    rfl
  exact congrArg Fin.val E

theorem rank_prev (m:Nat) (hm:2 < m) (x:V m) :
    rankNat m ((order m hm).prev x)=(2*m+1-1+rankNat m x) % (2*m+1) := by
  let e:=enum m hm
  have H:=IndexedCycle.prev_index (2*m+1) (by omega) e (e.inv x)
  rw [e.right] at H
  have E : rank m hm ((order m hm).prev x) = CyclicOrder.prev (by omega : 1 < 2*m+1) (rank m hm x) := by
    change e.inv ((order m hm).prev x)=_
    change (order m hm).prev x=e.forward (CyclicOrder.prev (by omega : 1 < 2*m+1) (e.inv x)) at H
    rw [H,e.left]
    rfl
  exact congrArg Fin.val E

theorem rainbow_iff (m:Nat) (hm:2 < m) (x y:V m) :
    (x,y)∈chain ((order m hm).row none) ↔ rankNat m x < 2*m ∧ rankNat m y=rankNat m x+1 := by
  rw [(order m hm).arcs]
  have H:rankNat m ((order m hm).prev none)=2*m := by
    rw [rank_prev];simp [rankNat,Nat.mod_eq_of_lt (by omega : 2*m < 2*m+1)]
  have B:=rank_bound m hm x
  constructor
  · intro ⟨h1,h2⟩
    have Hx:rankNat m x≠2*m:=fun he=>h1 (rank_inj m hm (he.trans H.symm))
    have hlt:rankNat m x < 2*m:=by omega
    refine ⟨hlt,?_⟩
    rw [h2,rank_next,Nat.mod_eq_of_lt (by omega :rankNat m x+1 < 2*m+1)]
  · intro ⟨h1,h2⟩
    refine ⟨?_,?_⟩
    · intro he
      rw [he,H] at h1
      omega
    · apply rank_inj m hm
      rw [rank_next,Nat.mod_eq_of_lt (by omega :rankNat m x+1 < 2*m+1)]
      exact h2


theorem aa_arc (m:Nat) (hm:2 < m) (a b:Fin m) :
    (Akey a,Akey b)∈chain ((order m hm).row none) ↔ a.val=0 ∧ b.val=1 := by
  rw [rainbow_iff]
  have ha:=a.isLt; have hb:=b.isLt
  unfold Akey
  simp only [rankNat]
  by_cases A0:a.val=0 <;> by_cases A1:a.val=1 <;> by_cases B0:b.val=0 <;> by_cases B1:b.val=1 <;>
    simp [A0,A1,B0,B1] <;> omega

theorem bb_arc (m:Nat) (hm:2 < m) (a b:Fin m) :
    (Bkey a,Bkey b)∈chain ((order m hm).row none) ↔ a.val=0 ∧ b.val=1 := by
  rw [rainbow_iff]
  have ha:=a.isLt; have hb:=b.isLt
  unfold Bkey
  simp only [rankNat]
  by_cases A0:a.val=0 <;> by_cases B0:b.val=0 <;> simp [A0,B0] <;> omega

theorem ab_arc (m:Nat) (hm:2 < m) (a b:Fin m) :
    (Akey a,Bkey b)∈chain ((order m hm).row none) ↔ 1 < a.val ∧ a=b := by
  rw [rainbow_iff]
  have ha:=a.isLt; have hb:=b.isLt
  have E:a=b ↔ a.val=b.val:=⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩
  rw [E]
  unfold Akey Bkey
  simp only [rankNat]
  by_cases A0:a.val=0 <;> by_cases A1:a.val=1 <;> by_cases B0:b.val=0 <;>
    simp [A0,A1,B0] <;> omega

theorem ba_arc (m:Nat) (hm:2 < m) (a b:Fin m) :
    (Bkey a,Akey b)∈chain ((order m hm).row none) ↔ a.val≠0 ∧ b=CyclicOrder.next (by omega : 1 < m) a := by
  rw [rainbow_iff]
  have ha:=a.isLt; have hb:=b.isLt
  have E:b=CyclicOrder.next (by omega : 1 < m) a ↔ b.val=(a.val+1) % m:=⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩
  rw [E]
  unfold Akey Bkey
  simp only [rankNat]
  by_cases h:a.val+1 < m
  · rw [Nat.mod_eq_of_lt h]
    by_cases A0:a.val=0 <;> by_cases B0:b.val=0 <;> by_cases B1:b.val=1 <;>
      simp [A0,B0,B1] <;> omega
  · have H:a.val+1=m:=by omega
    rw [H,Nat.mod_self]
    by_cases A0:a.val=0 <;> by_cases B0:b.val=0 <;> by_cases B1:b.val=1 <;>
      simp [A0,B0,B1] <;> omega

theorem none_arc (m:Nat) (hm:2 < m) (b:V m) :
    (none,b)∈chain ((order m hm).row none) ↔ b=Bkey (CyclicOrder.zero m (by omega)) := by
  rw [rainbow_iff]
  cases b with
  | none => simp [rankNat,Bkey]
  | some b =>
    cases b with
    | inl b =>
      have hb:=b.isLt
      simp only [rankNat,Bkey]
      by_cases h:b.val=0 <;> by_cases h1:b.val=1 <;> simp [h,h1] <;> omega
    | inr b =>
      have hb:=b.isLt
      simp only [rankNat,Bkey,Option.some.injEq,Sum.inr.injEq]
      have E:b=CyclicOrder.zero m (by omega) ↔ b.val=0:=⟨fun h=>congrArg Fin.val h,fun h=>Fin.ext h⟩
      rw [E]
      by_cases h:b.val=0 <;> simp [h] <;> omega

theorem no_to_none (m:Nat) (hm:2 < m) (a:V m) :
    (a,none)∉chain ((order m hm).row none) := by
  rw [rainbow_iff]
  simp [rankNat]

end RainbowOrder


/-! Module CycleEndpoint -/


namespace CycleEndpoint
open PathDouble IsoCore LatinProlong SystemBridge

theorem cyclic_transport {A B:Type} {m:Nat} (hm:1 < m) (e:Iso A B) (f:A → A)
    (h:Cyclic m hm f) : Cyclic m hm (conj e f) := by
  obtain ⟨o,H⟩ := h
  refine ⟨compose o e,?_⟩
  intro i
  simp [compose,conj,e.left,H]

theorem cyclic_square {A:Type} {m:Nat} (hm:1 < m) (ho:m % 2=1) (f:A → A)
    (h:Cyclic m hm f) : Cyclic m hm (fun a=>f (f a)) := by
  obtain ⟨e,H⟩ := h
  let d : Iso (Fin m) (Fin m) := ofBij (fun a=>a+a) ⟨CyclicLatin.double_inj ho,CyclicLatin.double_surj ho⟩
  refine ⟨compose d e,?_⟩
  intro i
  change f (f (e.forward (i+i)))=e.forward ((CyclicOrder.next hm i)+(CyclicOrder.next hm i))
  rw [H,H]
  change e.forward ((i+i)+CyclicOrder.one m hm+CyclicOrder.one m hm) = e.forward ((i+CyclicOrder.one m hm)+(i+CyclicOrder.one m hm))
  rw [CyclicLatin.double_add,CyclicLatin.add_assoc]

def parityIso (m:Nat) : Iso (Fin (2*m)) (Sum (Fin m) (Fin m)) where
  forward i:= if i.val % 2=0 then .inl ⟨i.val/2,by have h:=i.isLt; omega⟩
      else .inr ⟨i.val/2,by have h:=i.isLt; omega⟩
  inv i:=match i with
    | .inl a=>⟨2*a.val,by have h:=a.isLt; omega⟩
    | .inr a=>⟨2*a.val+1,by have h:=a.isLt; omega⟩
  left i:=by
    by_cases h:i.val % 2=0
    · simp [h]
      apply Fin.ext
      change 2*(i.val/2)=i.val
      omega
    · simp [h]
      apply Fin.ext
      change 2*(i.val/2)+1=i.val
      omega
  right i:=by
    cases i with
    | inl a =>
      have H:(2*a.val) % 2=0:=by omega
      simp [H]
    | inr a =>
      have H:(2*a.val+1) % 2≠0:=by omega
      simp [H]
      apply Fin.ext
      change (2*a.val+1)/2=a.val
      omega

def sumIso {A B C D:Type} (e:Iso A C) (f:Iso B D) : Iso (Sum A B) (Sum C D) where
  forward a:=match a with | .inl a=>.inl (e.forward a) | .inr b=>.inr (f.forward b)
  inv a:=match a with | .inl a=>.inl (e.inv a) | .inr b=>.inr (f.inv b)
  left a:=by cases a <;> simp [e.left,f.left]
  right a:=by cases a <;> simp [e.right,f.right]

def parityNext (m:Nat) (hm:1 < m) : Sum (Fin m) (Fin m)  →  Sum (Fin m) (Fin m)
  | .inl a=>.inr a
  | .inr a=>.inl (CyclicOrder.next hm a)

theorem parity_successor (m:Nat) (hm:1 < m) (i:Fin (2*m)) :
    (parityIso m).forward (CyclicOrder.next (by omega : 1 < 2*m) i) =
      parityNext m hm ((parityIso m).forward i) := by
  let j:=CyclicOrder.next (by omega : 1 < 2*m) i
  have H : j.val=(i.val+1) % (2*m) := by rfl
  have hi:=i.isLt
  change (parityIso m).forward j = parityNext m hm ((parityIso m).forward i)
  by_cases h:i.val % 2=0
  · have hlt:i.val+1 < 2*m := by omega
    rw [Nat.mod_eq_of_lt hlt] at H
    have hj:j.val % 2≠0:=by omega
    simp [parityIso,h,hj,parityNext]
    omega
  · by_cases hlt:i.val+1 < 2*m
    · rw [Nat.mod_eq_of_lt hlt] at H
      have hj:j.val % 2=0:=by omega
      have hh : i.val/2+1 < m := by omega
      simp [parityIso,h,hj,parityNext]
      apply Fin.ext
      simp only [CyclicOrder.next,Fin.val_add,CyclicOrder.one]
      rw [Nat.mod_eq_of_lt hh]
      omega
    · have he:i.val+1=2*m:=by omega
      rw [he,Nat.mod_self] at H
      have hj:j.val % 2=0:=by omega
      have hh:i.val/2+1=m:=by omega
      simp [parityIso,h,hj,parityNext]
      apply Fin.ext
      simp only [CyclicOrder.next,Fin.val_add,CyclicOrder.one]
      rw [hh,Nat.mod_self,H]

theorem double_cyclic {A:Type} (m:Nat) (hm:1 < m) (P Q:System A)
    (h:Cyclic m hm (fun a=>Q.finish (P.finish a))) :
    Cyclic (2*m) (by omega) (doubleEnd P Q) := by
  obtain ⟨e,H⟩:=h
  let ef : Iso (Fin m) A := compose e (ofBij (fun a=>Q.finish (P.finish a))
    (comp_bij _ _ P.finish_bij Q.finish_bij))
  refine ⟨compose (parityIso m) (sumIso e ef),?_⟩
  intro i
  change doubleEnd P Q ((sumIso e ef).forward ((parityIso m).forward i)) =
      (sumIso e ef).forward ((parityIso m).forward (CyclicOrder.next (by omega : 1 < 2*m) i))
  rw [parity_successor m hm i]
  generalize he : (parityIso m).forward i=x
  cases x with
  | inl a => rfl
  | inr a =>
    change Sum.inl (Q.finish (P.finish (e.forward a)))=Sum.inl (e.forward (CyclicOrder.next hm a))
    exact congrArg Sum.inl (H a)

theorem doubled {m:Nat} (hm:3 ≤ m) (P Q:System (Fin m))
    (h:Cyclic m (by omega) (fun a=>Q.finish (P.finish a))) :
    ∃ S:System (Fin (2*m)), Cyclic (2*m) (by omega) S.finish := by
  obtain ⟨R⟩ := LatinExist.exists_alternating m hm
  let e0:=sumFin m m
  have hsum: m+m=2*m:=by omega
  let e : Iso (Sum (Fin m) (Fin m)) (Fin (2*m)) := hsum ▸ e0
  let S:=relabel e (double P Q R)
  exact ⟨S,cyclic_transport (by omega) e _ (double_cyclic m (by omega) P Q h)⟩

theorem odd_double {m:Nat} (hm:3 ≤ m) (ho:m % 2=1) (P:System (Fin m))
    (h:Cyclic m (by omega) P.finish) :
    ∃ S:System (Fin (2*m)), Cyclic (2*m) (by omega) S.finish :=
  doubled hm P P (cyclic_square (by omega) ho P.finish h)

end CycleEndpoint


/-! Module OddExtension -/


namespace OddExtension
open PathDouble CycleSplice BuildAlternating LatinProlong RainbowOrder Augment IsoCore

def z (m:Nat) (hm:2 < m) : Fin m := CyclicOrder.zero m (by omega)
def o (m:Nat) (hm:2 < m) : Fin m := CyclicOrder.one m (by omega)

section Work
variable {m:Nat} (hm:2 < m) (P Q:System (Fin m))
variable (L:Fin m → Fin m → Fin m) (t:Fin m → Fin m) (hL:Latin L) (ht:Bij t)
variable (hc:Bij (fun a=>L a (t a)))


variable (i0:Fin m) (hfinish:P.finish i0=o m hm)
variable (hP:(z m hm,o m hm)∈chain (P.row i0))
variable (hQ:(z m hm,o m hm)∈chain (Q.row (z m hm)))

include hm in
noncomputable def alt : AlternatingRows (Fin m) :=
  BuildAlternating.build (CyclicOrder.build m (Nat.lt_trans (by decide : 1 < 2) hm)) L hL t ht hc

noncomputable def D : System (Sum (Fin m) (Fin m)) :=
  double P Q (alt hm L t hL ht hc)

theorem altStep (a i:Fin m) :
    (Sum.inr a,Sum.inl (CyclicOrder.next (Nat.lt_trans (by decide : 1 < 2) hm) a)) ∈
      chain ((alt hm L t hL ht hc).row i) ↔ a=i := by
  change (Sum.inr a,Sum.inl ((CyclicOrder.build m (Nat.lt_trans (by decide : 1 < 2) hm)).next a)) ∈
      chain (BuildAlternating.altRow (CyclicOrder.build m (Nat.lt_trans (by decide : 1 < 2) hm)) L hL t ht i) ↔ a=i
  rw [BuildAlternating.alt_BA,(CyclicOrder.build m (Nat.lt_trans (by decide : 1 < 2) hm)).left]
  exact ⟨fun h=>hc.1 h,fun h=>congrArg (fun a=>L a (t a)) h⟩

def Htail (j:Fin m) : V m :=
  if j.val=0 then Bkey (z m hm) else if j.val=1 then Akey (z m hm) else Akey j

def Atail (hm:2 < m) (j:Fin m) : V m :=
  if j.val=0 then none else Bkey j

def Sel (i:Sum (Fin m) (Fin m)) (x:V m) : Prop :=
  ∃ y, (x,y)∈chain ((order m hm).row none) ∧
       (x,y)∈edges (D hm P Q L t hL ht hc) i

include hfinish hP hQ in
theorem heavy_sel (i:Fin m) (x:V m) :
    Sel hm P Q L t hL ht hc (.inl i) x ↔ x=Htail hm (P.finish i) := by
  constructor
  · intro ⟨y,hy,he⟩
    cases y with
    | none => exact False.elim (no_to_none m hm x hy)
    | some y =>
      cases x with
      | none =>
        have h1:= (none_arc m hm (some y)).1 hy
        have h2:= (edge_none_some (D hm P Q L t hL ht hc) y (.inl i)).1 he
        change y=Sum.inl i at h2
        rw [h2] at h1
        cases h1
      | some x =>
        have e := (edge_some_some (D hm P Q L t hL ht hc) x y (.inl i)).1 he
        change (x,y)∈chain (heavy P Q i) at e
        cases x with
        | inl a =>
          cases y with
          | inl b =>
            obtain ⟨ha,hb⟩:=(aa_arc m hm a b).1 hy
            have a0:a=z m hm:=Fin.ext ha
            have b1:b=o m hm:=Fin.ext hb
            rw [a0,b1] at e
            have E := (heavyAA P Q _ _ i).1 e
            have hh:z m hm≠o m hm:=by intro h; have H:=congrArg Fin.val h; contradiction
            obtain ⟨j,hj,hu⟩:=P.cover _ _ hh
            have eq: i=i0 := (hu i E).trans (hu i0 hP).symm
            subst i
            simp [Htail,hfinish,z,o,a0,CyclicOrder.zero,CyclicOrder.one,Akey]
          | inr b =>
            obtain ⟨ha,hb⟩:=(ab_arc m hm a b).1 hy
            obtain ⟨h1,h2⟩:=(heavyAB P Q a b i).1 e
            rw [h1]
            simp [Htail,show a.val≠0 by omega,show a.val≠1 by omega,Akey]
        | inr a =>
          cases y with
          | inl b => exact False.elim (heavyBA P Q a b i e)
          | inr b =>
            obtain ⟨ha,hb⟩:=(bb_arc m hm a b).1 hy
            have a0:a=z m hm:=Fin.ext ha
            have b1:b=o m hm:=Fin.ext hb
            rw [a0,b1] at e
            have E:=(heavyBB P Q _ _ i).1 e
            have hh:z m hm≠o m hm:=by intro h; have H:=congrArg Fin.val h; contradiction
            obtain ⟨j,hj,hu⟩:=Q.cover _ _ hh
            have eq:P.finish i=z m hm:=(hu _ E).trans (hu _ hQ).symm
            simp [Htail,eq,z,CyclicOrder.zero,a0,Bkey]
  · intro hx
    subst x
    by_cases h0:(P.finish i).val=0
    · have e0:P.finish i=z m hm:=Fin.ext h0
      simp only [Htail,h0,if_pos rfl]
      refine ⟨Bkey (o m hm),(bb_arc m hm _ _).2 ⟨rfl,rfl⟩,?_⟩
      apply (edge_some_some (D hm P Q L t hL ht hc) _ _ (.inl i)).2
      change (Sum.inr (z m hm),Sum.inr (o m hm))∈chain (heavy P Q i)
      apply (heavyBB P Q _ _ i).2
      rw [e0]
      exact hQ
    · by_cases h1:(P.finish i).val=1
      · have e1:P.finish i=o m hm:=Fin.ext h1
        simp only [Htail,h0,h1,if_false,if_true]
        refine ⟨Akey (o m hm),(aa_arc m hm _ _).2 ⟨rfl,rfl⟩,?_⟩
        apply (edge_some_some (D hm P Q L t hL ht hc) _ _ (.inl i)).2
        change (Sum.inl (z m hm),Sum.inl (o m hm))∈chain (heavy P Q i)
        apply (heavyAA P Q _ _ i).2
        have E:=P.finish_bij.1 (e1.trans hfinish.symm)
        rwa [E]
      · simp only [Htail,h0,h1,if_false]
        refine ⟨Bkey (P.finish i),(ab_arc m hm _ _).2 ⟨by omega,rfl⟩,?_⟩
        apply (edge_some_some (D hm P Q L t hL ht hc) _ _ (.inl i)).2
        exact (heavyAB P Q _ _ i).2 ⟨rfl,rfl⟩

theorem light_sel (i:Fin m) (x:V m) :
    Sel hm P Q L t hL ht hc (.inr i) x ↔ x=Atail hm i := by
  constructor
  · intro ⟨y,hy,he⟩
    cases y with
    | none => exact False.elim (no_to_none m hm x hy)
    | some y =>
      cases x with
      | none =>
        have h1:=(none_arc m hm (some y)).1 hy
        have h2:=(edge_none_some (D hm P Q L t hL ht hc) y (.inr i)).1 he
        cases h1
        change Sum.inr (z m hm) = Sum.inr i at h2
        have E:=(Sum.inr.inj h2).symm
        simp [Atail,E,z,CyclicOrder.zero]
      | some x =>
        have e := (edge_some_some (D hm P Q L t hL ht hc) x y (.inr i)).1 he
        change (x,y)∈chain ((alt hm L t hL ht hc).row i) at e
        cases x with
        | inl a =>
          cases y with
          | inl b => exact False.elim ((alt hm L t hL ht hc).noAA a b i e)
          | inr b =>
            obtain ⟨ha,hb⟩:=(ab_arc m hm a b).1 hy
            subst b
            exact False.elim ((alt hm L t hL ht hc).noMatch a i e)
        | inr a =>
          cases y with
          | inr b => exact False.elim ((alt hm L t hL ht hc).noBB a b i e)
          | inl b =>
            obtain ⟨ha,hb⟩:=(ba_arc m hm a b).1 hy
            subst b
            have E:=(altStep hm L t hL ht hc a i).1 e
            subst i
            simp [Atail,ha,Bkey]
  · intro hx
    subst x
    by_cases h0:i.val=0
    · have E:i=z m hm:=Fin.ext h0
      simp only [Atail,h0,if_pos rfl]
      refine ⟨Bkey (z m hm),(none_arc m hm _).2 rfl,?_⟩
      apply (edge_none_some (D hm P Q L t hL ht hc) _ (.inr i)).2
      change Sum.inr (z m hm)=Sum.inr i
      rw [E]
    · simp only [Atail,h0,if_false]
      refine ⟨Akey (CyclicOrder.next (Nat.lt_trans (by decide : 1 < 2) hm) i),(ba_arc m hm _ _).2 ⟨h0,rfl⟩,?_⟩
      apply (edge_some_some (D hm P Q L t hL ht hc) _ _ (.inr i)).2
      exact (altStep hm L t hL ht hc i i).2 rfl

include hfinish hP hQ in
theorem rainbow_unique (i:Sum (Fin m) (Fin m)) :
   UniquePred (fun x=>x≠(order m hm).prev none ∧
      (x,(order m hm).next x)∈edges (D hm P Q L t hL ht hc) i) := by
  have E : ∀ x, (x≠(order m hm).prev none ∧
      (x,(order m hm).next x)∈edges (D hm P Q L t hL ht hc) i) ↔ Sel hm P Q L t hL ht hc i x := by
    intro x
    constructor
    · intro ⟨hx,he⟩
      exact ⟨_,((order m hm).arcs none x _).2 ⟨hx,rfl⟩,he⟩
    · intro ⟨y,hy,he⟩
      obtain ⟨hx,h⟩:=((order m hm).arcs none x y).1 hy
      exact ⟨hx,h ▸ he⟩
  cases i with
  | inl i =>
    have H : ∀ x, (x≠(order m hm).prev none ∧
      (x,(order m hm).next x)∈edges (D hm P Q L t hL ht hc) (.inl i)) ↔ x=Htail hm (P.finish i) :=
      fun x=>(E x).trans (heavy_sel hm P Q L t hL ht hc i0 hfinish hP hQ i x)
    exact ⟨_,(H _).2 rfl,fun x hx=>(H x).1 hx⟩
  | inr i =>
    have H : ∀ x, (x≠(order m hm).prev none ∧
      (x,(order m hm).next x)∈edges (D hm P Q L t hL ht hc) (.inr i)) ↔ x=Atail hm i :=
      fun x=>(E x).trans (light_sel hm P Q L t hL ht hc i x)
    exact ⟨_,(H _).2 rfl,fun x hx=>(H x).1 hx⟩


end Work
-- Reflection conjugates the reverse cyclic successor forward the forward one.
def reflect (k:Nat) : Iso (Fin k) (Fin k) where
  forward i:=⟨k-1-i.val,by have H:=i.isLt; omega⟩
  inv i:=⟨k-1-i.val,by have H:=i.isLt; omega⟩
  left i:=by apply Fin.ext; change k-1-(k-1-i.val)=i.val; have H:=i.isLt; omega
  right i:=by apply Fin.ext; change k-1-(k-1-i.val)=i.val; have H:=i.isLt; omega

theorem reflect_next (k:Nat) (hk:1 < k) (i:Fin k) :
    (reflect k).forward (CyclicOrder.next hk i)=CyclicOrder.prev hk ((reflect k).forward i) := by
  apply Fin.ext
  change k-1-(i.val+1) % k = (k-1+(k-1-i.val)) % k
  have hi:=i.isLt
  by_cases h:i.val+1 < k
  · rw [Nat.mod_eq_of_lt h]
    have E:k-1+(k-1-i.val)=k+(k-1-(i.val+1)):=by omega
    rw [E,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : k-1-(i.val+1) < k)]
  · have E:i.val+1=k:=by omega
    have H:k-1-i.val=0:=by omega
    rw [E,Nat.mod_self,H,Nat.sub_zero,Nat.add_zero,Nat.mod_eq_of_lt (by omega : k-1 < k)]

theorem rainbow_prev_cyclic (m:Nat) (hm:2 < m) :
    SystemBridge.Cyclic (2*m+1) (by omega) (order m hm).prev := by
  refine ⟨compose (reflect (2*m+1)) (enum m hm),?_⟩
  intro i
  change (order m hm).prev ((enum m hm).forward ((reflect (2*m+1)).forward i)) =
    (enum m hm).forward ((reflect (2*m+1)).forward (CyclicOrder.next (by omega : 1 < 2*m+1) i))
  change (IndexedCycle.indexed (2*m+1) (by omega) (enum m hm)).prev _ = _
  rw [IndexedCycle.prev_index,reflect_next]

theorem odd_extend (m:Nat) (hm:3 ≤ m) (P:System (Fin m)) :
    ∃ S:System (Fin (2*m+1)), SystemBridge.Cyclic (2*m+1) (by omega) S.finish := by
  have hm' : 2 < m := by omega
  obtain ⟨P',i,hf,hp⟩ := ReverseSystem.normalized (Nat.lt_trans (by decide : 1 < 2) hm') P
  change P'.finish i=o m hm' at hf
  let E:=ReverseSystem.swapIso (z m hm') (o m hm')
  let Q:=relabel E (ReverseSystem.reverse P')
  have hq : (z m hm',o m hm')∈chain (Q.row (z m hm')) := by
    apply (relabelArc E _ _ _ _).2
    have E0:E.inv (z m hm')=o m hm':=ReverseSystem.swap_to_left _ _
    have E1:E.inv (o m hm')=z m hm':=ReverseSystem.swap_to_right _ _
    rw [E0,E1]
    have H := ReverseSystem.reversed_arc P' i (z m hm') (o m hm') hp
    rw [hf] at H
    exact H
  obtain ⟨L,t,hL,ht,hc⟩:=LatinExist.have_latin m hm
  let D0:=D hm' P' Q L t hL ht hc
  let O:=order m hm'
  have Hne:∀ x,O.next x≠x:=IndexedCycle.next_ne (2*m+1) (by omega) (enum m hm')
  have HR:∀ i, UniquePred (fun x=>x≠O.prev none ∧ (x,O.next x)∈edges D0 i) :=
    rainbow_unique hm' P' Q L t hL ht hc i hf hp hq
  let S:=RainbowCut.build D0 O Hne HR
  let e:=isoSymm (enum m hm')
  refine ⟨relabel e S,?_⟩
  exact CycleEndpoint.cyclic_transport (by omega) e _ (rainbow_prev_cyclic m hm')

end OddExtension


/-! Module SeedsSystem -/

namespace SeedsSystem
open PathDouble CycleSplice LatinProlong IsoCore SystemBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows6 : List (List (Fin 6)) := [[0, 2, 3, 5, 4, 1], [1, 0, 4, 5, 3, 2], [2, 5, 0, 1, 4, 3], [3, 0, 5, 1, 2, 4], [4, 2, 0, 3, 1, 5], [5, 2, 1, 3, 4, 0]]
def row6 (a:Fin 6):List (Fin 6) := rows6.getD a.val []
def end6 (a:Fin 6):Fin 6 := (row6 a).getLastD 0

def sys6 : System (Fin 6) where
  row:=row6
  finish:=end6
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold UniquePred; decide

def cyc6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]
def cfun6 (a:Fin 6):Fin 6 := cyc6.getD a.val 0
theorem cb6: Bij cfun6 := by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)

theorem seed6_cyclic : Cyclic 6 (by decide) sys6.finish := by
  refine ⟨ofBij cfun6 cb6,?_⟩
  change ∀ i, end6 (cfun6 i) = cfun6 (CyclicOrder.next (by decide : 1 < 6) i)
  decide


def rows7 : List (List (Fin 7)) := [[0, 2, 3, 5, 4, 6, 1], [1, 0, 4, 5, 3, 6, 2], [2, 5, 6, 0, 1, 4, 3], [3, 0, 5, 1, 2, 6, 4], [4, 2, 0, 3, 1, 6, 5], [5, 2, 1, 3, 4, 0, 6], [6, 3, 2, 4, 1, 5, 0]]
def row7 (a:Fin 7):List (Fin 7) := rows7.getD a.val []
def end7 (a:Fin 7):Fin 7 := (row7 a).getLastD 0

def sys7 : System (Fin 7) where
  row:=row7
  finish:=end7
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold UniquePred; decide

def cyc7 : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]
def cfun7 (a:Fin 7):Fin 7 := cyc7.getD a.val 0
theorem cb7: Bij cfun7 := by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)

theorem seed7_cyclic : Cyclic 7 (by decide) sys7.finish := by
  refine ⟨ofBij cfun7 cb7,?_⟩
  change ∀ i, end7 (cfun7 i) = cfun7 (CyclicOrder.next (by decide : 1 < 7) i)
  decide


def rows8 : List (List (Fin 8)) := [[0, 2, 3, 5, 4, 6, 7, 1], [1, 0, 4, 7, 5, 3, 6, 2], [2, 5, 7, 6, 0, 1, 4, 3], [3, 0, 5, 1, 7, 2, 6, 4], [4, 2, 7, 0, 3, 1, 6, 5], [5, 2, 1, 3, 7, 4, 0, 6], [6, 3, 2, 4, 1, 5, 0, 7], [7, 3, 4, 5, 6, 1, 2, 0]]
def row8 (a:Fin 8):List (Fin 8) := rows8.getD a.val []
def end8 (a:Fin 8):Fin 8 := (row8 a).getLastD 0

def sys8 : System (Fin 8) where
  row:=row8
  finish:=end8
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold UniquePred; decide

def cyc8 : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
def cfun8 (a:Fin 8):Fin 8 := cyc8.getD a.val 0
theorem cb8: Bij cfun8 := by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)

theorem seed8_cyclic : Cyclic 8 (by decide) sys8.finish := by
  refine ⟨ofBij cfun8 cb8,?_⟩
  change ∀ i, end8 (cfun8 i) = cfun8 (CyclicOrder.next (by decide : 1 < 8) i)
  decide


def rows9 : List (List (Fin 9)) := [[0, 2, 3, 5, 4, 8, 6, 7, 1], [1, 0, 4, 7, 8, 5, 3, 6, 2], [2, 5, 7, 6, 8, 0, 1, 4, 3], [3, 0, 5, 1, 8, 7, 2, 6, 4], [4, 2, 7, 0, 3, 8, 1, 6, 5], [5, 8, 2, 1, 3, 7, 4, 0, 6], [6, 3, 2, 8, 4, 1, 5, 0, 7], [7, 3, 4, 5, 6, 1, 2, 0, 8], [8, 3, 1, 7, 5, 2, 4, 6, 0]]
def row9 (a:Fin 9):List (Fin 9) := rows9.getD a.val []
def end9 (a:Fin 9):Fin 9 := (row9 a).getLastD 0

def sys9 : System (Fin 9) where
  row:=row9
  finish:=end9
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold UniquePred; decide

def cyc9 : List (Fin 9) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
def cfun9 (a:Fin 9):Fin 9 := cyc9.getD a.val 0
theorem cb9: Bij cfun9 := by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)

theorem seed9_cyclic : Cyclic 9 (by decide) sys9.finish := by
  refine ⟨ofBij cfun9 cb9,?_⟩
  change ∀ i, end9 (cfun9 i) = cfun9 (CyclicOrder.next (by decide : 1 < 9) i)
  decide


def rows10 : List (List (Fin 10)) := [[0, 2, 3, 5, 4, 8, 9, 6, 7, 1], [1, 0, 4, 9, 7, 8, 5, 3, 6, 2], [2, 9, 5, 7, 6, 8, 0, 1, 4, 3], [3, 0, 5, 1, 8, 7, 2, 6, 9, 4], [4, 2, 7, 0, 9, 3, 8, 1, 6, 5], [5, 9, 8, 2, 1, 3, 7, 4, 0, 6], [6, 3, 2, 8, 4, 1, 5, 0, 7, 9], [7, 3, 4, 5, 6, 1, 9, 2, 0, 8], [8, 3, 9, 1, 7, 5, 2, 4, 6, 0], [9, 0, 3, 1, 2, 5, 8, 6, 4, 7]]
def row10 (a:Fin 10):List (Fin 10) := rows10.getD a.val []
def end10 (a:Fin 10):Fin 10 := (row10 a).getLastD 0

def sys10 : System (Fin 10) where
  row:=row10
  finish:=end10
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold UniquePred; decide

def cyc10 : List (Fin 10) := [0, 1, 2, 3, 4, 5, 6, 9, 7, 8]
def cfun10 (a:Fin 10):Fin 10 := cyc10.getD a.val 0
theorem cb10: Bij cfun10 := by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)

theorem seed10_cyclic : Cyclic 10 (by decide) sys10.finish := by
  refine ⟨ofBij cfun10 cb10,?_⟩
  change ∀ i, end10 (cfun10 i) = cfun10 (CyclicOrder.next (by decide : 1 < 10) i)
  decide


def rows11 : List (List (Fin 11)) := [[0, 2, 3, 10, 5, 4, 8, 9, 6, 7, 1], [1, 0, 4, 9, 10, 7, 8, 5, 3, 6, 2], [2, 9, 5, 7, 6, 8, 0, 1, 4, 10, 3], [3, 0, 5, 10, 1, 8, 7, 2, 6, 9, 4], [4, 2, 7, 0, 10, 9, 3, 8, 1, 6, 5], [5, 9, 8, 2, 1, 3, 7, 10, 4, 0, 6], [6, 3, 2, 10, 8, 4, 1, 5, 0, 7, 9], [7, 3, 4, 5, 6, 1, 9, 2, 0, 8, 10], [8, 3, 9, 1, 7, 5, 2, 4, 6, 10, 0], [9, 0, 3, 1, 10, 2, 5, 8, 6, 4, 7], [10, 6, 0, 9, 7, 4, 3, 5, 1, 2, 8]]
def row11 (a:Fin 11):List (Fin 11) := rows11.getD a.val []
def end11 (a:Fin 11):Fin 11 := (row11 a).getLastD 0

def sys11 : System (Fin 11) where
  row:=row11
  finish:=end11
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold UniquePred; decide

def cyc11 : List (Fin 11) := [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]
def cfun11 (a:Fin 11):Fin 11 := cyc11.getD a.val 0
theorem cb11: Bij cfun11 := by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)

theorem seed11_cyclic : Cyclic 11 (by decide) sys11.finish := by
  refine ⟨ofBij cfun11 cb11,?_⟩
  change ∀ i, end11 (cfun11 i) = cfun11 (CyclicOrder.next (by decide : 1 < 11) i)
  decide


def erows6 : List (List (Fin 6)) := [[0, 3, 4, 2, 1, 5], [1, 3, 5, 2, 0, 4], [2, 3, 0, 5, 4, 1], [3, 2, 5, 1, 4, 0], [4, 5, 3, 1, 0, 2], [5, 0, 1, 2, 4, 3]]
def erow6 (a:Fin 6):List (Fin 6) := erows6.getD a.val []
def eend6 (a:Fin 6):Fin 6 := (erow6 a).getLastD 0
def esys6 : System (Fin 6) where
  row:=erow6
  finish:=eend6
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold UniquePred; decide


def erows10 : List (List (Fin 10)) := [[0, 3, 2, 9, 1, 8, 4, 6, 5, 7], [1, 2, 4, 3, 7, 8, 5, 6, 0, 9], [2, 0, 1, 4, 7, 5, 3, 6, 9, 8], [3, 8, 6, 7, 4, 2, 5, 1, 9, 0], [4, 0, 7, 6, 1, 5, 8, 3, 9, 2], [5, 9, 4, 8, 7, 1, 0, 2, 6, 3], [6, 8, 9, 5, 2, 1, 7, 3, 0, 4], [7, 9, 6, 2, 3, 4, 5, 0, 8, 1], [8, 2, 7, 0, 5, 4, 9, 3, 1, 6], [9, 7, 2, 8, 0, 6, 4, 1, 3, 5]]
def erow10 (a:Fin 10):List (Fin 10) := erows10.getD a.val []
def eend10 (a:Fin 10):Fin 10 := (erow10 a).getLastD 0
def esys10 : System (Fin 10) where
  row:=erow10
  finish:=eend10
  start_eq:=by decide
  finish_eq:=by decide
  nodup:=by decide
  full:=by decide
  finish_bij:=by constructor <;> first | (unfold Function.Injective; decide) | (unfold Function.Surjective; decide)
  cover:=by unfold UniquePred; decide

end SeedsSystem

/-! Module ZigzagSystem -/

namespace ZigzagSystem
open PathDouble CycleSplice LatinProlong IsoCore CyclicLatin

def v (m i:Nat) : Nat := if i % 2=0 then if i=0 then 0 else m-i/2 else i/2+1
def d (m i:Nat) : Nat := if i % 2=0 then i+1 else m-(i+1)

theorem v_bound {m i:Nat} (hm:1 < m) (hi:i < m) : v m i < m := by
  unfold v
  split
  · split <;> omega
  · omega

def zig {m:Nat} (hm:1 < m) (i:Fin m) : Fin m := ⟨v m i.val,v_bound hm i.isLt⟩

theorem zig_inj {m:Nat} (hm:1 < m) (he:m % 2=0) : Function.Injective (zig hm) := by
  intro a b H
  have h : v m a.val=v m b.val := congrArg Fin.val H
  have ha:=a.isLt; have hb:=b.isLt
  apply Fin.ext
  unfold v at h
  by_cases A:a.val % 2=0 <;> by_cases B:b.val % 2=0 <;> by_cases A0:a.val=0 <;> by_cases B0:b.val=0 <;>
    simp [A,B,A0,B0] at h <;> omega

theorem zig_surj {m:Nat} (hm:1 < m) (he:m % 2=0) : Function.Surjective (zig hm) := by
  intro a;have ha:=a.isLt
  by_cases h0:a.val=0
  · exact ⟨⟨0,by omega⟩,Fin.ext (by simp [zig,v,h0])⟩
  · by_cases h:a.val ≤ m/2
    · let i:Fin m:=⟨2*a.val-1,by omega⟩
      refine ⟨i,Fin.ext ?_⟩
      have H:i.val % 2≠0:=by simp [i]; omega
      change v m i.val=a.val
      simp [v,H,i]
      omega
    · let i:Fin m:=⟨2*(m-a.val),by omega⟩
      refine ⟨i,Fin.ext ?_⟩
      have H:i.val % 2=0:=by simp [i]
      have H0:i.val≠0:=by simp [i]; omega
      change v m i.val=a.val
      simp [v,H,H0,i]
      omega

theorem d_nonzero {m i:Nat} (hi:i+1 < m) : 0 < d m i ∧ d m i < m := by
  unfold d;split <;> omega

theorem d_inj {m i j:Nat} (he:m % 2=0) (hi:i+1 < m) (hj:j+1 < m)
    (h:d m i=d m j) : i=j := by
  unfold d at h
  by_cases A:i % 2=0 <;> by_cases B:j % 2=0 <;> simp [A,B] at h <;> omega

theorem d_surj {m a:Nat} (he:m % 2=0) (ha:0 < a) (hb:a < m) :
    ∃ i,i+1 < m ∧ d m i=a := by
  by_cases H:a % 2=0
  · refine ⟨m-a-1,by omega,?_⟩
    have H1:(m-a-1) % 2≠0:=by omega
    simp [d,H1]
    omega
  · refine ⟨a-1,by omega,?_⟩
    have H1:(a-1) % 2=0:=by omega
    simp [d,H1]
    omega

theorem v_step {m i:Nat} (hm:1 < m) (hi:i+1 < m) :
    v m (i+1)=(v m i+d m i) % m := by
  by_cases H:i % 2=0
  · have H1:(i+1) % 2≠0:=by omega
    by_cases H0:i=0
    · subst i
      simp [v,d,Nat.mod_eq_of_lt (by omega : 1 < m)]
    · simp only [v,d,H,H1,H0,if_true,if_false]
      have E:m-i/2+(i+1)=m+((i+1)/2+1):=by omega
      rw [E,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : (i+1)/2+1 < m)]
  · have H1:(i+1) % 2=0:=by omega
    have H0:i+1≠0:=by omega
    simp only [v,d,H,H1,H0,if_true,if_false]
    have Hlt:i/2+1+(m-(i+1)) < m:=by omega
    rw [Nat.mod_eq_of_lt Hlt]
    omega

theorem zig_step {m i:Nat} (hm:1 < m) (hi:i+1 < m) :
    zig hm ⟨i+1,hi⟩ = zig hm ⟨i,by omega⟩ + (⟨d m i,(d_nonzero hi).2⟩:Fin m) := by
  apply Fin.ext
  exact v_step hm hi

def row {m:Nat} (hm:1 < m) (a:Fin m) : List (Fin m) :=
  List.ofFn (fun i=>a+zig hm i)

def mid (m:Nat) (hm:1 < m) : Fin m := ⟨m/2,by omega⟩

theorem row_get {m:Nat} (hm:1 < m) (a:Fin m) (i:Nat) (hi:i < m) :
    (row hm a)[i]'(by simpa [row] using hi)=a+zig hm ⟨i,hi⟩ := by
  unfold row
  rw [List.getElem_ofFn]

theorem zig_start {m:Nat} (hm:1 < m) : zig hm ⟨0,by omega⟩ = CyclicOrder.zero m hm := by rfl

theorem zig_last {m:Nat} (hm:1 < m) (he:m % 2=0) :
    zig hm ⟨m-1,by omega⟩=mid m hm := by
  apply Fin.ext
  change v m (m-1)=m/2
  have H:(m-1) % 2≠0:=by omega
  simp [v,H]
  omega

theorem row_start {m:Nat} (hm:1 < m) (a:Fin m) : (row hm a).head?=some a := by
  rw [List.head?_eq_getElem?,row,List.getElem?_ofFn,dif_pos (by omega : 0 < m),zig_start,CyclicOrder.add_zero]

theorem row_end {m:Nat} (hm:1 < m) (he:m % 2=0) (a:Fin m) : (row hm a).getLast?=some (a+mid m hm) := by
  rw [List.getLast?_eq_getElem?,row,List.length_ofFn,List.getElem?_ofFn,dif_pos (by omega : m-1 < m),zig_last hm he]

theorem row_nodup {m:Nat} (hm:1 < m) (he:m % 2=0) (a:Fin m) : (row hm a).Nodup :=
  CyclicOrder.nodup_ofFn _ (fun _ _ h=>zig_inj hm he ((latin_add_row a).1 h))

theorem row_full {m:Nat} (hm:1 < m) (he:m % 2=0) (a b:Fin m) : b∈row hm a := by
  obtain ⟨c,hc⟩:=(latin_add_row a).2 b
  obtain ⟨i,hi⟩:=zig_surj hm he c
  exact List.mem_ofFn.mpr ⟨i,by simp [hi,hc]⟩

theorem row_cover {m:Nat} (hm:1 < m) (he:m % 2=0) (a b:Fin m) (hne:a≠b) :
    UniquePred (fun s=>(a,b)∈chain (row hm s)) := by
  let delta:=b-a
  have Hdelta : a+delta=b := by rw [add_comm]; exact sub_add_right b a
  have hpos : 0 < delta.val := by
    by_cases h:delta.val=0
    · have H : delta=CyclicOrder.zero m hm := Fin.ext h
      rw [H,CyclicOrder.add_zero] at Hdelta
      exact False.elim (hne Hdelta)
    · omega
  obtain ⟨i,hi,hd⟩:=d_surj he hpos delta.isLt
  have Hd : (⟨d m i,(d_nonzero hi).2⟩:Fin m)=delta := Fin.ext hd
  let z0:=zig hm (⟨i,by omega⟩:Fin m)
  let s:=a-z0
  have Hs:s+z0=a:=sub_add_right a z0
  have Hs1 : s+zig hm ⟨i+1,hi⟩=b := by
    rw [zig_step hm hi,Hd,←add_assoc]
    exact Hs ▸ Hdelta
  refine ⟨s,?_ ,?_⟩
  · apply (CyclicOrder.chain_get _ _ _).2
    refine ⟨i,by simpa [row] using hi,?_,?_⟩
    · rw [row_get hm s i (by omega)]
      exact Hs
    · rw [row_get hm s (i+1) hi]
      exact Hs1
  · intro t ht
    obtain ⟨j,hj,hja,hjb⟩:=(CyclicOrder.chain_get _ _ _).1 ht
    have hj':j+1 < m:=by simpa [row] using hj
    rw [row_get hm t j (by omega)] at hja
    rw [row_get hm t (j+1) hj',zig_step hm hj',←add_assoc,hja] at hjb
    have H : (⟨d m j,(d_nonzero hj').2⟩:Fin m)=delta :=
      (latin_add_row a).1 (hjb.trans Hdelta.symm)
    have Hj : j=i := d_inj he hj' hi ((congrArg Fin.val H).trans hd.symm)
    subst j
    exact (latin_add_col z0).1 (hja.trans Hs.symm)

def build (m:Nat) (hm:1 < m) (he:m % 2=0) : System (Fin m) where
  row:=row hm
  finish:=fun a=>a+mid m hm
  start_eq:=row_start hm
  finish_eq:=row_end hm he
  nodup:=row_nodup hm he
  full:=row_full hm he
  finish_bij:=latin_add_col _
  cover:=row_cover hm he

end ZigzagSystem


/-! Module MultipleFour -/

namespace MultipleFour
open PathDouble IsoCore LatinProlong CycleEndpoint SystemBridge

def eVal (m i:Nat):Nat := 2*(i/4)+i % 2+(if 2 ≤ i % 4 then m/2 else 0)

theorem e_bound {m i:Nat} (hm:m % 4=0) (hi:i < m) : eVal m i < m := by
  unfold eVal
  split <;> omega

def eFun {m:Nat} (hm:m % 4=0) (i:Fin m) :Fin m := ⟨eVal m i.val,e_bound hm i.isLt⟩

theorem e_bij {m:Nat} (hm:m % 4=0) : Bij (eFun hm) := by
  refine ⟨?_,?_⟩
  · intro a b h
    have H:eVal m a.val=eVal m b.val:=congrArg Fin.val h
    have ha:=a.isLt; have hb:=b.isLt
    apply Fin.ext
    unfold eVal at H
    split at H <;> split at H <;> omega
  · intro b
    have hb:=b.isLt
    by_cases h:b.val < m/2
    · let a:Fin m:=⟨4*(b.val/2)+b.val % 2,by omega⟩
      refine ⟨a,Fin.ext ?_⟩
      change eVal m a.val=b.val
      unfold eVal
      have H:a.val % 4 < 2:=by simp [a]; omega
      rw [if_neg (by omega : ¬2 ≤ a.val % 4)]
      change 2*((4*(b.val/2)+b.val % 2)/4)+(4*(b.val/2)+b.val % 2) % 2+0=b.val
      omega
    · let a:Fin m:=⟨4*((b.val-m/2)/2)+(b.val-m/2) % 2+2,by omega⟩
      refine ⟨a,Fin.ext ?_⟩
      change eVal m a.val=b.val
      unfold eVal
      have H:2 ≤ a.val % 4:=by simp [a]; omega
      rw [if_pos H]
      change 2*((4*((b.val-m/2)/2)+(b.val-m/2) % 2+2)/4)+(4*((b.val-m/2)/2)+(b.val-m/2) % 2+2) % 2+m/2=b.val
      omega

def cVal (i:Nat):Nat := if i % 4=0 then i+2 else if i % 4=2 then i-2 else i

theorem c_bound {m i:Nat} (hm:m % 4=0) (hi:i < m) : cVal i < m := by
  unfold cVal
  split <;> try split
  all_goals omega

def cFun {m:Nat} (hm:m % 4=0) (i:Fin m) :Fin m := ⟨cVal i.val,c_bound hm i.isLt⟩

theorem c_involutive {m:Nat} (hm:m % 4=0) (i:Fin m) : cFun hm (cFun hm i)=i := by
  apply Fin.ext
  change cVal (cVal i.val)=i.val
  unfold cVal
  by_cases h:i.val % 4=0
  · have H:(i.val+2) % 4=2:=by omega
    simp [h,H] <;> omega
  · by_cases h2:i.val % 4=2
    · have H:(i.val-2) % 4=0:=by omega
      simp [h,h2,H];omega
    · simp [h,h2]

def cIso {m:Nat} (hm:m % 4=0) : Iso (Fin m) (Fin m) :=
  ⟨cFun hm,cFun hm,c_involutive hm,c_involutive hm⟩

theorem e_shift {m x:Nat} (hm:4 ≤ m) (h4:m % 4=0) (hx:x < m) :
    (eVal m x+m/2) % m = 2*(x/4)+x % 2+(if 2 ≤ x % 4 then 0 else m/2) := by
  unfold eVal
  by_cases h:2 ≤ x % 4
  · rw [if_pos h,if_pos h]
    have E:2*(x/4)+x % 2+m/2+m/2=m+(2*(x/4)+x % 2):=by omega
    rw [E,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega),Nat.add_zero]
  · rw [if_neg h,if_neg h]
    rw [Nat.add_zero,Nat.mod_eq_of_lt (by omega)]

theorem block_partner {m:Nat} (hm:4 ≤ m) (h4:m % 4=0) (i:Fin m) :
    eFun h4 (CyclicOrder.next (by omega : 1 < m) (cFun h4 i)) +
      ZigzagSystem.mid m (by omega) =
    eFun h4 (cFun h4 (CyclicOrder.next (by omega : 1 < m) i)) := by
  apply Fin.ext
  change (eVal m ((cVal i.val+1) % m)+m/2) % m =
    eVal m (cVal ((i.val+1) % m))
  have hi:=i.isLt
  rw [e_shift hm h4 (Nat.mod_lt _ (by omega))]
  by_cases hlast:i.val+1=m
  · have H:i.val % 4=3:=by omega
    have H0:i.val % 4≠0:=by omega
    have H2:i.val % 4≠2:=by omega
    simp only [cVal,H0,H2,if_false,hlast,Nat.mod_self]
    simp [eVal,cVal]
  · have hi1:i.val+1 < m:=by omega
    rw [Nat.mod_eq_of_lt hi1]
    have hc1:cVal i.val+1 < m:=by
      unfold cVal
      split <;> try split
      all_goals omega
    rw [Nat.mod_eq_of_lt hc1]
    unfold cVal
    split <;> try split <;> try split <;> try split
    all_goals unfold eVal
    all_goals try split
    all_goals try split
    all_goals omega

theorem compatible {m:Nat} (hm:4 ≤ m) (h4:m % 4=0) :
    ∃ f:Fin m → Fin m, Cyclic m (by omega) f ∧
      Cyclic m (by omega) (fun a=>f a + ZigzagSystem.mid m (by omega)) := by
  let e:=ofBij (eFun h4) (e_bij h4)
  let f:=conj e (CyclicOrder.next (by omega : 1 < m))
  refine ⟨f,⟨e,?_⟩,⟨compose (cIso h4) e,?_⟩⟩
  · intro i; simp [f,conj,e.left]
  · intro i
    change f (e.forward (cFun h4 i)) + ZigzagSystem.mid m (by omega) =
      e.forward (cFun h4 (CyclicOrder.next (by omega : 1 < m) i))
    simp only [f,conj,e.left]
    exact block_partner hm h4 i

end MultipleFour


/-! Module Compatible -/


namespace Compatible
open PathDouble IsoCore CycleEndpoint SystemBridge LatinProlong

theorem relabel_end {m:Nat} (hm:1 < m) (P:System (Fin m)) (f:Fin m → Fin m)
    (hP:Cyclic m hm P.finish) (hf:Cyclic m hm f) :
    ∃ Q:System (Fin m), Q.finish=f := by
  obtain ⟨e,hE⟩:=hP
  obtain ⟨d,hD⟩:=hf
  let g:=compose (isoSymm e) d
  refine ⟨relabel g P,?_⟩
  funext a
  rw [←d.right a]
  change g.forward (P.finish (g.inv (d.forward (d.inv a)))) = f (d.forward (d.inv a))
  have H : g.inv (d.forward (d.inv a)) = e.forward (d.inv a) := by simp [g,compose,isoSymm,d.left]
  rw [H,hE,hD]
  simp [g,compose,isoSymm,e.left]

def IsCompatible (m:Nat) (hm:1 < m) : Prop :=
  ∃ (Q:System (Fin m)) (f:Fin m → Fin m), Cyclic m hm f ∧
    Cyclic m hm (fun a=>Q.finish (f a))

theorem double_compatible {m:Nat} (hm:3 ≤ m) (P:System (Fin m))
    (hP:Cyclic m (by omega) P.finish) (h:IsCompatible m (by omega)) :
    ∃ S:System (Fin (2*m)), Cyclic (2*m) (by omega) S.finish := by
  obtain ⟨Q,f,hf,hgf⟩:=h
  obtain ⟨P',he⟩:=relabel_end (by omega) P f hP hf
  apply doubled hm P' Q
  rw [he]
  exact hgf

theorem compatible_four {m:Nat} (hm:4 ≤ m) (h4:m % 4=0) :
    IsCompatible m (by omega) := by
  obtain ⟨f,hf,hgf⟩ := MultipleFour.compatible hm h4
  exact ⟨ZigzagSystem.build m (by omega) (by omega),f,hf,hgf⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def f6 (a:Fin 6):Fin 6 := ([4, 5, 1, 0, 2, 3] : List (Fin 6)).getD a.val 0
def cf6 (a:Fin 6):Fin 6 := ([0, 4, 2, 1, 5, 3] : List (Fin 6)).getD a.val 0
def cg6 (a:Fin 6):Fin 6 := ([0, 2, 4, 1, 3, 5] : List (Fin 6)).getD a.val 0
theorem compatible6 : IsCompatible 6 (by decide) := by
  refine ⟨SeedsSystem.esys6,f6,?_,?_⟩
  · have H:Bij cf6:=by constructor <;> first | (unfold Function.Injective;decide) | (unfold Function.Surjective;decide)
    refine ⟨ofBij cf6 H,?_⟩
    change ∀ i, f6 (cf6 i)=cf6 (CyclicOrder.next (by decide : 1 < 6) i)
    decide
  · have H:Bij cg6:=by constructor <;> first | (unfold Function.Injective;decide) | (unfold Function.Surjective;decide)
    refine ⟨ofBij cg6 H,?_⟩
    change ∀ i, SeedsSystem.eend6 (f6 (cg6 i))=cg6 (CyclicOrder.next (by decide : 1 < 6) i)
    decide


def f10 (a:Fin 10):Fin 10 := ([2, 9, 7, 8, 0, 3, 4, 1, 6, 5] : List (Fin 10)).getD a.val 0
def cf10 (a:Fin 10):Fin 10 := ([0, 2, 7, 1, 9, 5, 3, 8, 6, 4] : List (Fin 10)).getD a.val 0
def cg10 (a:Fin 10):Fin 10 := ([0, 8, 4, 7, 9, 3, 6, 2, 1, 5] : List (Fin 10)).getD a.val 0
theorem compatible10 : IsCompatible 10 (by decide) := by
  refine ⟨SeedsSystem.esys10,f10,?_,?_⟩
  · have H:Bij cf10:=by constructor <;> first | (unfold Function.Injective;decide) | (unfold Function.Surjective;decide)
    refine ⟨ofBij cf10 H,?_⟩
    change ∀ i, f10 (cf10 i)=cf10 (CyclicOrder.next (by decide : 1 < 10) i)
    decide
  · have H:Bij cg10:=by constructor <;> first | (unfold Function.Injective;decide) | (unfold Function.Surjective;decide)
    refine ⟨ofBij cg10 H,?_⟩
    change ∀ i, SeedsSystem.eend10 (f10 (cg10 i))=cg10 (CyclicOrder.next (by decide : 1 < 10) i)
    decide

end Compatible

/-! Module N2Induction -/


/-! Abstract arithmetic induction skeleton for the constructive order-two proof.
The hypotheses are precisely the ordinary construction lemmas in N2-PROOF.md,
not assumed in a final formal proof. -/
namespace N2Induction

theorem all_orders (Good EvenEnd : Nat  →  Prop)
    (seed : ∀ k, 6  ≤  k  →  k  ≤  11  →  Good k)
    (oddExtend : ∀ m, 6  ≤  m  →  Good m  →  Good (2*m+1))
    (oddDouble : ∀ m, 6  ≤  m  →  m % 2=1  →  Good m  →  Good (2*m))
    (evenDouble : ∀ m, 6  ≤  m  →  Good m  →  EvenEnd m  →  Good (2*m))
    (evenFour : ∀ m, 6  ≤  m  →  m % 4=0  →  EvenEnd m)
    (evenSix : EvenEnd 6)
    (evenTen : EvenEnd 10)
    (evenFromOdd : ∀ u, 7  ≤  u  →  u % 2=1  →  Good u  →  EvenEnd (2*u)) :
    ∀ k, 6  ≤  k  →  Good k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hsmall : k  ≤  11
    · exact seed k hk hsmall
    · let m := k/2
      have hm : 6  ≤  m := by simp [m]; omega
      have hmk : m  <  k := by simp [m]; omega
      have hM := ih m hmk hm
      by_cases hkodd : k % 2=1
      · have he : k=2*m+1 := by simp [m]; omega
        rw [he]
        exact oddExtend m hm hM
      · have he : k=2*m := by simp [m]; omega
        rw [he]
        by_cases hmod : m % 2=1
        · exact oddDouble m hm hmod hM
        · apply evenDouble m hm hM
          by_cases hf : m % 4=0
          · exact evenFour m hm hf
          · by_cases h6 : m=6
            · simpa [h6] using evenSix
            · by_cases h10 : m=10
              · simpa [h10] using evenTen
              · let u := m/2
                have hu : 7  ≤  u := by simp [u]; omega
                have huodd : u % 2=1 := by simp [u]; omega
                have huk : u < k := by simp [u,m]; omega
                have heu : m=2*u := by simp [u]; omega
                have hU := ih u huk (by omega)
                rw [heu]
                exact evenFromOdd u hu huodd hU

end N2Induction


/-! Module N2Assembly -/


namespace N2Assembly
open SystemBridge PathDouble CycleEndpoint Compatible OddExtension

def Good (m:Nat) : Prop := ∃ hm : 1 < m, ∃ P:System (Fin m), Cyclic m hm P.finish

def Comp (m:Nat) : Prop := ∃ hm:1 < m, IsCompatible m hm

theorem seed (k:Nat) (hlo:6 ≤ k) (hhi:k ≤ 11) : Good k := by
  by_cases h:k=6
  · subst k; exact ⟨by decide,SeedsSystem.sys6,SeedsSystem.seed6_cyclic⟩
  · by_cases h7:k=7
    · subst k; exact ⟨by decide,SeedsSystem.sys7,SeedsSystem.seed7_cyclic⟩
    · by_cases h8:k=8
      · subst k; exact ⟨by decide,SeedsSystem.sys8,SeedsSystem.seed8_cyclic⟩
      · by_cases h9:k=9
        · subst k; exact ⟨by decide,SeedsSystem.sys9,SeedsSystem.seed9_cyclic⟩
        · by_cases h10:k=10
          · subst k; exact ⟨by decide,SeedsSystem.sys10,SeedsSystem.seed10_cyclic⟩
          · have h11:k=11:=by omega
            subst k; exact ⟨by decide,SeedsSystem.sys11,SeedsSystem.seed11_cyclic⟩

-- The only remaining infinite input: compatibility at twice an odd order ≥7.
theorem all_good (remaining : ∀ u, 7 ≤ u  →  u % 2=1  →  Good u  →  Comp (2*u)) :
    ∀ k, 6 ≤ k  →  Good k := by
  apply N2Induction.all_orders Good Comp seed
  · intro m hm h
    obtain ⟨_,P,hP⟩:=h
    exact ⟨by omega,odd_extend m (by omega) P⟩
  · intro m hm ho h
    obtain ⟨_,P,hP⟩:=h
    exact ⟨by omega,odd_double (by omega) ho P hP⟩
  · intro m hm h he
    obtain ⟨_,P,hP⟩:=h
    obtain ⟨_,hC⟩:=he
    exact ⟨by omega,double_compatible (by omega) P hP hC⟩
  · intro m hm he
    exact ⟨by omega,compatible_four (by omega) he⟩
  · exact ⟨by decide,compatible6⟩
  · exact ⟨by decide,compatible10⟩
  · exact remaining

theorem all_n2_large (remaining : ∀ u, 7 ≤ u  →  u % 2=1  →  Good u  →  Comp (2*u)) :
    ∀ k, 6 ≤ k  →  ∃ w:Nat → Fin k, N2Block.IsDeBruijn 2 k w ∧
      ∀ s L (a b:Fin k), L ≤ k^2  →  N2Block.occ w a s L ≤ N2Block.occ w b s L+2 := by
  intro k hk
  obtain ⟨h,P,hP⟩:=all_good remaining k hk
  exact cyclic_to_debruijn h P hP

end N2Assembly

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


/-! Module N2Conditional -/

namespace N2Conditional
open N2Assembly

-- This is the exact order-two branch, conditional on the ONE remaining
-- infinite construction (compatible system at twice an odd order >=7).
theorem orderTwo (remaining : ∀ u, 7 ≤ u  →  u % 2=1  →  Good u  →  Comp (2*u)) :
    ∀ k, 2 ≤ k  →  k≠3  →  k≠4  → 
      ∃ w:Nat → Fin k, N2Block.IsDeBruijn 2 k w ∧
      ∀ s L (a b:Fin k), L ≤ k^2  →  N2Block.occ w a s L  ≤  N2Block.occ w b s L+2 := by
  intro k hk h3 h4
  by_cases h2:k=2
  · subst k
    exact ⟨SmallWords.w2,SmallWords.two⟩
  · by_cases h5:k=5
    · subst k
      exact ⟨SmallWords.w5,SmallWords.five⟩
    · exact all_n2_large remaining k (by omega)
end N2Conditional

/-! Module Reroot -/


namespace Reroot
open PathDouble CycleSplice CycleCut LatinProlong IsoCore

-- Relabel a directed Hamilton decomposition and move its chosen root forward the front.
theorem split_mem {A:Type} (x:A) (l:List A) (h:x∈l) : ∃ p q,l=p++x::q := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨[],l,rfl⟩
    · obtain ⟨p,q,H⟩:=ih h
      exact ⟨y::p,q,by simp [H]⟩

theorem map_some_of_no_none {A:Type} (l:List (Option A)) (h:none∉l) :
    ∃ r:List A, l=r.map some := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    cases x with
    | none => simp at h
    | some x =>
      obtain ⟨r,H⟩:=ih (by simpa using h)
      exact ⟨x::r,by simp [H]⟩

structure Cycles (A I:Type) where
  row : I  →  List (Option A)
  nonempty : ∀ i,row i≠[]
  nodup : ∀ i,(row i).Nodup
  full : ∀ i a,a∈row i
  cover : ∀ a b,a≠b  →  UniquePred (fun i=>(a,b)∈closed (row i) (nonempty i))

def fromSystem {A:Type} (P:System A) : Cycles A A where
  row:=Augment.aug P
  nonempty:=Augment.aug_nonempty P
  nodup:=Augment.aug_nodup P
  full:=Augment.aug_full P
  cover:=Augment.edge_cover P

-- Cut only the seam immediately before the root; the closing arc is restored.
theorem rotate_closed {A:Type} (p q:List A) (hp:p≠[]) (hq:q≠[])
    (h:p++q≠[]) (h':q++p≠[]) (a b:A) :
    (a,b)∈closed (p++q) h ↔ (a,b)∈closed (q++p) h' := by
  rw [two_cycle_join p q hp hq h,two_cycle_join q p hq hp h']
  simp only [List.mem_append,List.mem_singleton]
  grind only

structure RootedRow {A:Type} (l:List (Option A)) (hl:l≠[]) where
  path : List A
  perm : (none::path.map some).Perm l
  edge : ∀ a b, (a,b)∈closed (none::path.map some) (by simp) ↔ (a,b)∈closed l hl

theorem closed_congr {A:Type} (l r:List A) (hl:l≠[]) (hr:r≠[]) (e:l=r) :
    closed l hl = closed r hr := by cases e; rfl

theorem root_row {A:Type} (l:List (Option A)) (hl:l≠[]) (nd:l.Nodup)
    (hr:none∈l) : Nonempty (RootedRow l hl) := by
  obtain ⟨p,q,H⟩:=split_mem none l hr
  have nd' : (none::(q++p)).Nodup := by
    have hp : (none::(q++p)).Perm l := by
      rw [H]
      change ((none::q)++p).Perm (p++none::q)
      exact List.perm_append_comm
    exact hp.nodup_iff.mpr nd
  obtain ⟨r,E⟩:=map_some_of_no_none (q++p) (List.nodup_cons.mp nd').1
  have R : none::r.map some = (none::q)++p := by rw [←E]; rfl
  refine ⟨⟨r,?_,?_⟩⟩
  · rw [R,H]
    exact List.perm_append_comm
  · intro a b
    rw [closed_congr _ _ _ (by cases p <;> simp) R, closed_congr _ _ _ (by cases p <;> simp) H]
    cases p with
    | nil => rw [closed_congr _ _ _ (by simp) (by simp : (none::q)++[] = none::q)]; rfl
    | cons x p =>
      have hh : (x::p)++none::q ≠ [] := by simp
      have hh' : (none::q)++x::p ≠ [] := by simp
      have F := rotate_closed (x::p) (none::q) (by simp) (by simp) hh hh' a b
      exact F.symm

noncomputable def rooted {A I:Type} (C:Cycles A I) (i:I) :
    RootedRow (C.row i) (C.nonempty i) :=
  Classical.choice (root_row _ _ (C.nodup i) (C.full i none))

noncomputable def path {A I:Type} (C:Cycles A I) (i:I) : List A := (rooted C i).path

theorem path_full {A I:Type} (C:Cycles A I) (i:I) (a:A) : a∈path C i := by
  have H := (rooted C i).perm.mem_iff.mpr (C.full i (some a))
  simpa [path] using H

theorem path_nodup {A I:Type} (C:Cycles A I) (i:I) : (path C i).Nodup := by
  have H := (rooted C i).perm.nodup_iff.mpr (C.nodup i)
  have H' := (List.nodup_cons.mp H).2
  exact List.Pairwise.of_map some (fun _ _ h e => h (congrArg some e)) H'

theorem path_ne {A I:Type} (C:Cycles A I) (a:A) (i:I) : path C i≠[] := by
  intro h
  have H:=path_full C i a
  simp [h] at H

noncomputable def start {A I:Type} (C:Cycles A I) (a:A) (i:I) : A :=
  (path C i).head (path_ne C a i)

noncomputable def finish {A I:Type} (C:Cycles A I) (a:A) (i:I) : A :=
  (path C i).getLast (path_ne C a i)

theorem edge_eq {A I:Type} (C:Cycles A I) (a:A) (i:I) :
    closed (none::(path C i).map some) (by simp) =
      [(none,some (start C a i))] ++
      (chain (path C i)).map (fun p=>(some p.1,some p.2)) ++
      [(some (finish C a i),none)] := by
  have hn : (path C i).map some ≠ [] := by simp [path_ne C a i]
  change closed ([none]++(path C i).map some) (by simp) = _
  rw [two_cycle_join [none] ((path C i).map some) (by simp) hn]
  have H := List.head?_eq_some_head hn
  rw [List.head?_map,List.head?_eq_some_head (path_ne C a i)] at H
  have J := List.getLast?_eq_some_getLast hn
  rw [List.getLast?_map,List.getLast?_eq_some_getLast (path_ne C a i)] at J
  rw [←Option.some.inj H,←Option.some.inj J,chain_map]
  rfl

theorem start_iff {A I:Type} (C:Cycles A I) (a b:A) (i:I) :
    (none,some b)∈closed (C.row i) (C.nonempty i) ↔ b=start C a i := by
  rw [←(rooted C i).edge,show (rooted C i).path=path C i from rfl,edge_eq C a i]
  simp [List.mem_map]

theorem finish_iff {A I:Type} (C:Cycles A I) (a b:A) (i:I) :
    (some b,none)∈closed (C.row i) (C.nonempty i) ↔ b=finish C a i := by
  rw [←(rooted C i).edge,show (rooted C i).path=path C i from rfl,edge_eq C a i]
  simp [List.mem_map]

theorem arc_iff {A I:Type} (C:Cycles A I) (a b c:A) (i:I) :
    (some b,some c)∈closed (C.row i) (C.nonempty i) ↔ (b,c)∈chain (path C i) := by
  rw [←(rooted C i).edge,show (rooted C i).path=path C i from rfl,edge_eq C a i]
  simp [List.mem_map]

theorem start_bij {A I:Type} (C:Cycles A I) (a:A) : Bij (start C a) := by
  refine ⟨?_,?_⟩
  · intro i j h
    obtain ⟨k,hk,hu⟩:=C.cover none (some (start C a j)) (by simp)
    exact (hu i ((start_iff C a _ i).2 h.symm)).trans
      (hu j ((start_iff C a _ j).2 rfl)).symm
  · intro b
    obtain ⟨i,hi,_⟩:=C.cover none (some b) (by simp)
    exact ⟨i,((start_iff C a b i).1 hi).symm⟩

theorem finish_bij {A I:Type} (C:Cycles A I) (a:A) : Bij (finish C a) := by
  refine ⟨?_,?_⟩
  · intro i j h
    obtain ⟨k,hk,hu⟩:=C.cover (some (finish C a j)) none (by simp)
    exact (hu i ((finish_iff C a _ i).2 h.symm)).trans
      (hu j ((finish_iff C a _ j).2 rfl)).symm
  · intro b
    obtain ⟨i,hi,_⟩:=C.cover (some b) none (by simp)
    exact ⟨i,((finish_iff C a b i).1 hi).symm⟩

noncomputable def normalize {A I:Type} (C:Cycles A I) (a:A) : System A := by
  let e:=ofBij (start C a) (start_bij C a)
  refine ⟨fun b=>path C (e.inv b), fun b=>finish C a (e.inv b),?_,?_,?_,?_,?_,?_⟩
  · intro b
    rw [List.head?_eq_some_head (path_ne C a (e.inv b))]
    exact congrArg some (e.right b)
  · intro b
    exact List.getLast?_eq_some_getLast _
  · intro b; exact path_nodup C _
  · intro b c; exact path_full C _ _
  · exact comp_bij e.inv (finish C a) (invBij e) (finish_bij C a)
  · intro b c h
    obtain ⟨i,hi,hu⟩:=C.cover (some b) (some c) (fun he=>h (Option.some.inj he))
    refine ⟨e.forward i,?_,?_⟩
    · simp only [e.left]
      exact (arc_iff C a b c i).1 hi
    · intro j hj
      have H:=hu (e.inv j) ((arc_iff C a b c _).2 hj)
      rw [←e.right j,H]

theorem closed_map {A B:Type} (f:A → B) (l:List A) (h:l≠[]) (hm:l.map f≠[]) :
    closed (l.map f) hm = (closed l h).map (fun p=>(f p.1,f p.2)) := by
  unfold closed
  rw [chain_map,List.map_append]
  have H:=List.head?_eq_some_head hm
  rw [List.head?_map,List.head?_eq_some_head h] at H
  have J:=List.getLast?_eq_some_getLast hm
  rw [List.getLast?_map,List.getLast?_eq_some_getLast h] at J
  rw [←Option.some.inj H,←Option.some.inj J]
  rfl

def relabelCycles {A B I:Type} (C:Cycles A I) (e:Iso (Option A) (Option B)) :
    Cycles B I where
  row i := (C.row i).map e.forward
  nonempty i := by simp [C.nonempty i]
  nodup i := List.Pairwise.map e.forward (fun _ _ h q=>h ((toBij e).1 q)) (C.nodup i)
  full i b := List.mem_map.mpr ⟨e.inv b,C.full i _,e.right b⟩
  cover := by
    intro a b h
    have h' : e.inv a≠e.inv b := fun he=>h ((invBij e).1 he)
    have H (i:I) : (a,b)∈closed ((C.row i).map e.forward) (by simp [C.nonempty i]) ↔
        (e.inv a,e.inv b)∈closed (C.row i) (C.nonempty i) := by
      rw [closed_map e.forward _ (C.nonempty i)]
      constructor
      · intro h
        obtain ⟨⟨x,y⟩,hm,he⟩:=List.mem_map.mp h
        have hx : x=e.inv a := (toBij e).1 ((congrArg Prod.fst he).trans (e.right a).symm)
        have hy : y=e.inv b := (toBij e).1 ((congrArg Prod.snd he).trans (e.right b).symm)
        rwa [hx,hy] at hm
      · intro h
        exact List.mem_map.mpr ⟨(e.inv a,e.inv b),h,by simp [e.right]⟩
    obtain ⟨i,hi,hu⟩:=C.cover _ _ h'
    exact ⟨i,(H i).2 hi,fun j hj=>hu j ((H j).1 hj)⟩

noncomputable def swapRoot {A:Type} (a:A) : Iso (Option A) (Option A) := by
  classical
  let f : Option A → Option A := fun x=>if x=none then some a else if x=some a then none else x
  have H : ∀ x,f (f x)=x := by
    intro x
    by_cases h:x=none
    · subst x; simp [f]
    · by_cases h':x=some a
      · subst x; simp [f]
      · simp [f,h,h']
  exact ⟨f,f,H,H⟩

noncomputable def reroot {A:Type} (P:System A) (a:A) : System A :=
  normalize (relabelCycles (fromSystem P) (swapRoot a)) a

theorem normalize_endpoint {A I:Type} (C:Cycles A I) (a b c:A) :
    (normalize C a).finish b=c ↔ ∃ i,
      (none,some b)∈closed (C.row i) (C.nonempty i) ∧
      (some c,none)∈closed (C.row i) (C.nonempty i) := by
  let e:=ofBij (start C a) (start_bij C a)
  change finish C a (e.inv b)=c ↔ _
  constructor
  · intro h
    refine ⟨e.inv b, (start_iff C a b _).2 (e.right b).symm,?_⟩
    exact (finish_iff C a c _).2 h.symm
  · intro ⟨i,hb,hc⟩
    have Hb := (start_iff C a b i).1 hb
    have Hc := (finish_iff C a c i).1 hc
    change b=e.forward i at Hb
    rw [Hb,e.left,←Hc]

theorem relabel_edge {A B I:Type} (C:Cycles A I) (e:Iso (Option A) (Option B))
    (i:I) (a b:Option B) :
    (a,b)∈closed ((relabelCycles C e).row i) ((relabelCycles C e).nonempty i) ↔
      (e.inv a,e.inv b)∈closed (C.row i) (C.nonempty i) := by
  change (a,b)∈closed ((C.row i).map e.forward) (by simp [C.nonempty i]) ↔ _
  rw [closed_map e.forward _ (C.nonempty i)]
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hm,he⟩:=List.mem_map.mp h
    have hx : x=e.inv a := (toBij e).1 ((congrArg Prod.fst he).trans (e.right a).symm)
    have hy : y=e.inv b := (toBij e).1 ((congrArg Prod.snd he).trans (e.right b).symm)
    rwa [hx,hy] at hm
  · intro h
    exact List.mem_map.mpr ⟨(e.inv a,e.inv b),h,by simp [e.right]⟩

theorem reroot_endpoint {A:Type} (P:System A) (a b c:A) :
    (reroot P a).finish b=c ↔ ∃ i,
      (some a,(swapRoot a).inv (some b))∈Augment.edges P i ∧
      ((swapRoot a).inv (some c),some a)∈Augment.edges P i := by
  unfold reroot
  rw [normalize_endpoint]
  have H : (swapRoot a).inv none=some a := by
    classical
    simp [swapRoot]
  constructor
  · intro ⟨i,hb,hc⟩
    refine ⟨i,?_,?_⟩
    · have E:=(relabel_edge (fromSystem P) (swapRoot a) i none (some b)).1 hb
      rw [H] at E; exact E
    · have E:=(relabel_edge (fromSystem P) (swapRoot a) i (some c) none).1 hc
      rw [H] at E; exact E
  · intro ⟨i,hb,hc⟩
    refine ⟨i,?_,?_⟩
    · apply (relabel_edge (fromSystem P) (swapRoot a) i none (some b)).2
      rw [H]; exact hb
    · apply (relabel_edge (fromSystem P) (swapRoot a) i (some c) none).2
      rw [H]; exact hc

end Reroot

/-! Module DoubleReroot -/


namespace DoubleReroot
open PathDouble LatinProlong Reroot Augment BuildAlternating CycleSplice

theorem swap_inv_same {A:Type} (a:A) : (swapRoot a).inv (some a)=none := by
  classical
  simp [swapRoot]

theorem swap_inv_diff {A:Type} (a b:A) (h:b≠a) : (swapRoot a).inv (some b)=some b := by
  classical
  simp [swapRoot,h]

def exchange {A:Type} [DecidableEq A] (a:A) : Sum A A → Sum A A
  | .inl b => if b=a then .inr a else .inl b
  | .inr b => if b=a then .inl a else .inr b

variable {A:Type} [DecidableEq A] (P Q:System A) (R:AlternatingRows A) (a:A)

theorem old_edges (b c:A) (i:A) :
    (some a,(swapRoot a).inv (some b))∈edges P i ∧
      ((swapRoot a).inv (some c),some a)∈edges P i ↔
    (some (Sum.inl a),(swapRoot (Sum.inl a : Sum A A)).inv (some
       (if b=a then Sum.inr a else Sum.inl b)))∈edges (double P Q R) (.inl i) ∧
    ((swapRoot (Sum.inl a : Sum A A)).inv (some (Sum.inl c)),some (Sum.inl a))∈
      edges (double P Q R) (.inl i) := by
  classical
  by_cases hb:b=a <;> by_cases hc:c=a
  · subst b; subst c
    simp [swap_inv_same,swap_inv_diff,edge_some_none,edge_none_some,edge_some_some,
      double, doubleRow, doubleEnd,heavyAB]
    grind
  · subst b
    simp [swap_inv_same,swap_inv_diff,edge_some_none,edge_some_some,
      double, doubleRow, doubleEnd,heavyAB,heavyAA,hc]
    grind
  · subst c
    have hb' : (Sum.inl b : Sum A A)≠Sum.inl a := by simpa using hb
    simp [swap_inv_same,swap_inv_diff,edge_some_none,edge_none_some,edge_some_some,
      double,doubleRow,doubleEnd,heavyAA,hb,hb']
  · have hb' : (Sum.inl b : Sum A A)≠Sum.inl a := by simpa using hb
    have hc' : (Sum.inl c : Sum A A)≠Sum.inl a := by simpa using hc
    simp [swap_inv_diff,edge_some_some,double,doubleRow,heavyAA,hb,hb',hc,hc']

theorem old_finish (b:A) :
    (reroot (double P Q R) (.inl a)).finish
       (if b=a then Sum.inr a else Sum.inl b) = Sum.inl ((reroot P a).finish b) := by
  classical
  apply (reroot_endpoint _ _ _ _).2
  obtain ⟨i,hi,hj⟩ := (reroot_endpoint P a b ((reroot P a).finish b)).1 rfl
  exact ⟨.inl i,(old_edges P Q R a b _ i).1 ⟨hi,hj⟩⟩

variable (O:BuildAlternating.CyclicOrder A) (L:A → A → A) (hL:Latin L)
    (t:A → A) (ht:Bij t) (hc:Bij (fun a=>L a (t a)))

noncomputable def rho (b:A) : A :=
  inverse t ht (inverse (L (O.prev a)) (hL.1 (O.prev a)) (L a (t b)))

theorem rho_eq (b:A) : L (O.prev a) (t (rho a O L hL t ht b)) = L a (t b) := by
  unfold rho
  rw [inverse_right t ht,inverse_right (L (O.prev a)) (hL.1 (O.prev a))]

theorem new_finish (b:A) :
    (reroot (double P Q (BuildAlternating.build O L hL t ht hc)) (.inl a)).finish
       (if b=a then Sum.inl a else Sum.inr b) = Sum.inr (rho a O L hL t ht b) := by
  classical
  let c:=rho a O L hL t ht b
  obtain ⟨s,hs⟩:=hc.2 (L a (t b))
  have hc' : L (O.prev a) (t c)=L s (t s) := (rho_eq a O L hL t ht b).trans hs.symm
  apply (reroot_endpoint _ _ _ _).2
  refine ⟨.inr s,?_,?_⟩
  · by_cases hb:b=a
    · subst b
      have hsa:s=a:=hc.1 hs
      subst s
      simp [swap_inv_same,edge_some_none,double,doubleEnd]
    · have hsa:a≠s := by
        intro h
        subst s
        exact hb (ht.1 ((hL.1 a).1 hs.symm))
      have hh : (Sum.inr b : Sum A A)≠Sum.inl a := by simp
      simp [hb,swap_inv_diff _ _ hh,edge_some_some,double,doubleRow,BuildAlternating.build,
        alt_AB,hsa,hs]
  · have hh : (Sum.inr c : Sum A A)≠Sum.inl a := by simp
    rw [swap_inv_diff _ _ hh,edge_some_some]
    exact (alt_BA O L hL t ht s a c).2 hc'

theorem finish_formula (b:Sum A A) :
    (reroot (double P Q (BuildAlternating.build O L hL t ht hc)) (.inl a)).finish (exchange a b) =
      match b with
      | .inl x => Sum.inl ((reroot P a).finish x)
      | .inr x => Sum.inr (rho a O L hL t ht x) := by
  cases b with
  | inl x => exact old_finish P Q _ a x
  | inr x => exact new_finish P Q a O L hL t ht hc x

end DoubleReroot

/-! Module SignBridge -/


namespace SignBridge
open PathDouble LatinProlong DoubleReroot Reroot Equiv Equiv.Perm BuildAlternating

noncomputable def asPerm {A:Type} (f:A → A) (h:Bij f) : Equiv.Perm A :=
  Equiv.ofBijective f h

noncomputable def endPerm {A:Type} (P:System A) : Equiv.Perm A :=
  asPerm P.finish P.finish_bij

@[simp] theorem asPerm_apply {A:Type} (f:A → A) (h:Bij f) (a:A) : asPerm f h a=f a := rfl
@[simp] theorem endPerm_apply {A:Type} (P:System A) (a:A) : endPerm P a=P.finish a := rfl

variable {A:Type} [DecidableEq A] [Fintype A]
variable (P Q:System A) (a:A) (O:BuildAlternating.CyclicOrder A)
  (L:A → A → A) (hL:Latin L) (t:A → A) (ht:Bij t) (hc:Bij (fun a=>L a (t a)))

noncomputable def rhoPerm : Equiv.Perm A :=
  (asPerm t ht).symm.trans ((asPerm (L (O.prev a)) (hL.1 _)).symm.trans
    ((asPerm (L a) (hL.1 _)).trans (asPerm t ht)))
-- Use right-forward-left composition consistent with permutation multiplication.
noncomputable def rhoPerm' : Equiv.Perm A :=
  (asPerm t ht)⁻¹ * (asPerm (L (O.prev a)) (hL.1 _))⁻¹ *
    asPerm (L a) (hL.1 _) * asPerm t ht

theorem rhoPerm_apply (b:A) : rhoPerm' a O L hL t ht b=rho a O L hL t ht b := by
  apply ht.1
  apply (hL.1 (O.prev a)).1
  rw [rho_eq a O L hL t ht b]
  change (asPerm (L (O.prev a)) (hL.1 _)) ((asPerm t ht)
    ((asPerm t ht).symm ((asPerm (L (O.prev a)) (hL.1 _)).symm (L a (t b))))) = L a (t b)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem exchange_eq (b:Sum A A) :
    exchange a b=Equiv.swap (Sum.inl a : Sum A A) (Sum.inr a) b := by
  cases b with
  | inl x => by_cases h:x=a <;> simp [exchange,h,Equiv.swap_apply_def]
  | inr x => by_cases h:x=a <;> simp [exchange,h,Equiv.swap_apply_def]

theorem end_perm_formula :
    endPerm (reroot (double P Q (BuildAlternating.build O L hL t ht hc)) (.inl a)) *
      Equiv.swap (Sum.inl a : Sum A A) (Sum.inr a) =
    Equiv.sumCongr (endPerm (reroot P a)) (rhoPerm' a O L hL t ht) := by
  ext b
  rw [mul_apply,←exchange_eq,endPerm_apply,finish_formula]
  cases b <;> simp [rhoPerm_apply]

theorem end_sign_formula :
    sign (endPerm (reroot (double P Q (BuildAlternating.build O L hL t ht hc)) (.inl a))) =
      -(sign (endPerm (reroot P a)) * sign (rhoPerm' a O L hL t ht)) := by
  have H:=congrArg sign (end_perm_formula P Q a O L hL t ht hc)
  rw [Equiv.Perm.sign_mul,sign_swap (by simp),sign_sumCongr] at H
  have J:=congrArg (fun x:ℤˣ => x * (-1)) H
  simpa [mul_assoc] using J

theorem rho_sign :
    sign (rhoPerm' a O L hL t ht) =
      sign (asPerm (L (O.prev a)) (hL.1 _)) * sign (asPerm (L a) (hL.1 _)) := by
  simp only [rhoPerm',Equiv.Perm.sign_mul,sign_inv]
  have H := Int.units_mul_self (sign (asPerm t ht))
  calc
    _ = (sign (asPerm t ht) * sign (asPerm t ht)) *
      (sign (asPerm (L (O.prev a)) (hL.1 _)) * sign (asPerm (L a) (hL.1 _))) := by ac_rfl
    _ = _ := by simp [H]

end SignBridge

/-! Module MixedSign -/


namespace MixedSign
open SignBridge LatinProlong CyclicLatin N2Latins Equiv Equiv.Perm

theorem add_sign {m:Nat} (ho:m % 2=1) (b:Fin m) :
    sign (asPerm (fun a=>a+b) (CyclicLatin.latin_add_col b))=1 := by
  let d:=half ho b
  let p:=asPerm (fun a=>a+d) (CyclicLatin.latin_add_col d)
  have E : asPerm (fun a=>a+b) (CyclicLatin.latin_add_col b)=p*p := by
    apply Equiv.ext
    intro a
    change a+b=(a+d)+d
    rw [CyclicLatin.add_assoc,show d+d=b from double_half ho b]
  rw [E,Equiv.Perm.sign_mul,Int.units_mul_self]

theorem none_row_eq {m:Nat} (ho:m % 2=1) (hm:1 < m) :
    N2Latins.second ho hm none =
      lift (lift (fun b => (b-N2Latins.one m hm)+half ho (N2Latins.one m hm))) := by
  funext b
  cases b with
  | none => rfl
  | some b =>
    cases b with
    | none => rfl
    | some b =>
      have hsh : (b-N2Latins.one m hm)+N2Latins.one m hm=b := sub_add_right _ _
      have hne : b≠b-N2Latins.one m hm := by
        intro h
        have H:=N2Latins.shift_ne hm (b-N2Latins.one m hm)
        exact H (hsh.trans h)
      simp [N2Latins.second,prolong,unshift,lift,N2Latins.first,hne,N2Latins.base]
      have H:=shifted_transversal_values ho (b-N2Latins.one m hm) (N2Latins.one m hm)
      rw [hsh] at H
      exact H

theorem row_none_sign {m:Nat} (ho:m % 2=1) (hm:1 < m) :
    sign (asPerm (N2Latins.second ho hm none) ((N2Latins.second_latin ho hm).1 _))=1 := by
  let p:=asPerm (fun a=>a+N2Latins.one m hm) (CyclicLatin.latin_add_col _)
  let q:=asPerm (fun a=>a+half ho (N2Latins.one m hm)) (CyclicLatin.latin_add_col _)
  have E : asPerm (N2Latins.second ho hm none) ((N2Latins.second_latin ho hm).1 _)=
      (p.symm.trans q).optionCongr.optionCongr := by
    apply Equiv.ext
    intro b
    change N2Latins.second ho hm none b = _
    rw [none_row_eq]
    cases b with
    | none => rfl
    | some b =>
      cases b with
      | none => rfl
      | some b =>
        have H:p.symm b=b-N2Latins.one m hm := by
          apply p.injective
          rw [p.apply_symm_apply]
          change b=(b-N2Latins.one m hm)+N2Latins.one m hm
          exact (sub_add_right _ _).symm
        change some (some ((b-N2Latins.one m hm)+half ho (N2Latins.one m hm))) =
          some (some (q (p.symm b)))
        rw [H]
        rfl
  rw [E,Equiv.optionCongr_sign,Equiv.optionCongr_sign,sign_trans,sign_symm,add_sign ho,add_sign ho]
  rfl

theorem row_e_sign {m:Nat} (ho:m % 2=1) (hm:1 < m) :
    sign (asPerm (N2Latins.second ho hm (some none)) ((N2Latins.second_latin ho hm).1 _))=(-1) := by
  have E : asPerm (N2Latins.second ho hm (some none)) ((N2Latins.second_latin ho hm).1 _) =
    Equiv.swap (some none : Option (Option (Fin m))) none := by
    apply Equiv.ext
    intro b
    change N2Latins.second ho hm (some none) b = _
    cases b with
    | none => simp [N2Latins.second,prolong,shift,lift,N2Latins.first,Equiv.swap_apply_def]
    | some b =>
      cases b with
      | none => simp [N2Latins.second,prolong,shift,lift,N2Latins.first,Equiv.swap_apply_def]
      | some b =>
        simp [N2Latins.second,prolong,shift,lift,N2Latins.first,N2Latins.base,
          CyclicLatin.idempotent_diag,Equiv.swap_apply_def]
  rw [E,sign_swap (by simp)]

end MixedSign

/-! Module ChooseEven -/


namespace ChooseEven
open Equiv Equiv.Perm PathDouble LatinProlong SignBridge DoubleReroot Reroot IsoCore

theorem perm_two {A:Type} [DecidableEq A] (a b x y:A) (hab:a≠b) (hxy:x≠y) :
    ∃ p:Equiv.Perm A, p a=x ∧ p b=y := by
  let f:=Equiv.swap a x
  have H:f a=x := Equiv.swap_apply_left _ _
  have h:f b≠x := fun he=>hab (f.injective (H.trans he.symm))
  let g:=Equiv.swap (f b) y
  refine ⟨g*f,?_,?_⟩
  · rw [mul_apply,H]
    exact Equiv.swap_apply_of_ne_of_ne h.symm hxy
  · exact Equiv.swap_apply_left _ _

theorem choose_product {A:Type} (rowSign:A → ℤˣ) (x y z:A)
    (hxy:x≠y) (hxz:x≠z) (hyz:y≠z) (hp:rowSign x=1) (hn:rowSign y=(-1))
    (d:ℤˣ) : ∃ r s, r≠s ∧ rowSign r * rowSign s=d := by
  rcases Int.units_eq_one_or d with hd|hd
  · rcases Int.units_eq_one_or (rowSign z) with hz|hz
    · exact ⟨x,z,hxz,by rw [hp,hz,hd]; simp⟩
    · exact ⟨y,z,hyz,by rw [hn,hz,hd]; simp⟩
  · exact ⟨x,y,hxy,by rw [hp,hn,hd]; simp⟩

variable {A:Type} [DecidableEq A] [Fintype A]

theorem rearrange_latin (L:A → A → A) (hL:Latin L) (p:Equiv.Perm A) :
    Latin (fun a b=>L (p a) b) := by
  exact ⟨fun a=>hL.1 _,fun b=>comp_bij p (fun a=>L a b) p.bijective (hL.2 b)⟩

theorem even_system (P:System A) (a:A) (O:BuildAlternating.CyclicOrder A)
    (ha:O.prev a≠a) (L:A → A → A) (hL:Latin L) (t:A → A) (ht:Bij t)
    (hc:Bij (fun a=>L a (t a))) (x y z:A)
    (hxy:x≠y) (hxz:x≠z) (hyz:y≠z)
    (hp:sign (asPerm (L x) (hL.1 x))=1) (hn:sign (asPerm (L y) (hL.1 y))=(-1)) :
    ∃ Q:System (Sum A A), sign (endPerm Q)=1 := by
  let d:=sign (endPerm (reroot P a))
  obtain ⟨r,s,hrs,hprod⟩:= choose_product (fun b=>sign (asPerm (L b) (hL.1 b)))
    x y z hxy hxz hyz hp hn (-d)
  obtain ⟨p,hr,hs⟩:=perm_two (O.prev a) a r s ha hrs
  let K : A → A → A := fun a b=>L (p a) b
  let kL:=rearrange_latin L hL p
  let v : A → A := fun a=>t (p a)
  let hv : Bij v := comp_bij p t p.bijective ht
  let hcv : Bij (fun a=>K a (v a)) := comp_bij p (fun b=>L b (t b)) p.bijective hc
  let Q:=reroot (double P P (BuildAlternating.build O K kL v hv hcv)) (.inl a)
  refine ⟨Q,?_⟩
  change sign (endPerm (reroot (double P P (BuildAlternating.build O K kL v hv hcv)) (.inl a)))=1
  rw [end_sign_formula,rho_sign]
  have h1 : asPerm (K (O.prev a)) (kL.1 _) = asPerm (L r) (hL.1 r) := by
    apply Equiv.ext
    intro b
    change L (p (O.prev a)) b=L r b
    rw [hr]
  have h2 : asPerm (K a) (kL.1 _) = asPerm (L s) (hL.1 s) := by
    apply Equiv.ext
    intro b
    change L (p a) b=L s b
    rw [hs]
  rw [h1,h2,hprod]
  change -(d * -d) = 1
  simp [Int.units_mul_self]

def toEquiv {A B:Type} (e:Iso A B) : A≃B := ⟨e.forward,e.inv,e.left,e.right⟩

theorem relabel_sign {A B:Type} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]
    (e:Iso A B) (P:System A) : sign (endPerm (relabel e P))=sign (endPerm P) := by
  have E : endPerm (relabel e P)=((toEquiv e).symm.trans (endPerm P)).trans (toEquiv e) := by
    apply Equiv.ext
    intro a
    rfl
  rw [E,sign_symm_trans_trans]

theorem even_twice_odd (u:Nat) (hu:7 ≤ u) (ho:u % 2=1) (P:System (Fin u)) :
    ∃ Q:System (Fin (2*u)), sign (endPerm Q)=1 := by
  let q:=u-2
  have hq : 4 < q:=by omega
  have hqo:q % 2=1:=by omega
  have he:q+2=u:=by omega
  let e0:=compose (ofBij (lift (optionFin q).forward) (lift_bij _ (toBij (optionFin q))))
    (optionFin (q+1))
  let e : Iso (Option (Option (Fin q))) (Fin u) := he ▸ e0
  let O:=IndexedCycle.indexed u (by omega) (isoSymm e)
  let a : Option (Option (Fin q)):=none
  have ha : O.prev a≠a := by
    intro h
    have H:=O.right a
    rw [h] at H
    exact IndexedCycle.next_ne u (by omega) (isoSymm e) a H
  obtain ⟨Q,hQ⟩:=even_system (relabel (isoSymm e) P) a O ha
    (N2Latins.second hqo (by omega)) (N2Latins.second_latin hqo (by omega))
    (N2SecondTrans.colMap hq) (N2SecondTrans.colMap_bij hq)
    (N2SecondTrans.second_transversal hqo hq)
    none (some none) (some (some ⟨0,by omega⟩)) (by simp) (by simp) (by simp)
    (MixedSign.row_none_sign hqo (by omega)) (MixedSign.row_e_sign hqo (by omega))
  let d0:=compose (CycleEndpoint.sumIso e e) (sumFin u u)
  have E:u+u=2*u:=by omega
  let d:Iso (Sum (Option (Option (Fin q))) (Option (Option (Fin q)))) (Fin (2*u)):=E ▸ d0
  exact ⟨relabel d Q,(relabel_sign d Q).trans hQ⟩

end ChooseEven

/-! Module FactorBridge -/


namespace FactorBridge
open Equiv Equiv.Perm PathDouble SignBridge SystemBridge N2Assembly CycleEndpoint Compatible IsoCore LatinProlong

theorem cyclic_of_full {m:Nat} (hm:1 < m) (p:Equiv.Perm (Fin m))
    (hp:p.IsCycleOn Set.univ) : Cyclic m hm p := by
  let a : Fin m := ⟨0,by omega⟩
  have hu : p.IsCycleOn (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) := by simpa using hp
  have hmem : a∈(Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have hcard : (Finset.univ : Finset (Fin m)).card=m := by simp
  let f : Fin m → Fin m := fun i=>(p^i.val) a
  have hf : Bij f := by
    refine ⟨?_,?_⟩
    · intro i j h
      have H: i.val ≡ j.val [MOD (Finset.univ : Finset (Fin m)).card] :=
        (hu.pow_apply_eq_pow_apply hmem).mp h
      rw [hcard] at H
      exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using H)
    · intro b
      obtain ⟨n,hn,H⟩:=hu.exists_pow_eq hmem (Finset.mem_univ b)
      exact ⟨⟨n,by omega⟩,H⟩
  refine ⟨ofBij f hf,?_⟩
  intro i
  change p ((p^i.val) a) = (p^(CyclicOrder.next hm i).val) a
  have H : p ((p^i.val) a) = (p^(i.val+1)) a := by rw [pow_succ',mul_apply]
  rw [H]
  apply (hu.pow_apply_eq_pow_apply hmem).2
  rw [hcard]
  change (i.val+1) % m = ((i.val+1) % m) % m
  exact (Nat.mod_mod _ _).symm

-- Astra's standalone theorem need only use this precise finite-cycle interface.
def Factorization : Prop :=
  ∀ (m:Nat), 1 < m  →  ∀ g:Equiv.Perm (Fin m), sign g=1  → 
    ∃ f:Equiv.Perm (Fin m), f.IsCycleOn Set.univ ∧ (g*f).IsCycleOn Set.univ

theorem remaining (factor:Factorization) : ∀ u, 7 ≤ u  →  u % 2=1  →  Good u  →  Comp (2*u) := by
  intro u hu ho H
  obtain ⟨_,P,_⟩:=H
  obtain ⟨Q,hQ⟩:=ChooseEven.even_twice_odd u hu ho P
  obtain ⟨f,hf,hgf⟩:=factor (2*u) (by omega) (endPerm Q) hQ
  refine ⟨by omega,Q,f,cyclic_of_full (by omega) f hf,?_⟩
  exact cyclic_of_full (by omega) (endPerm Q*f) hgf

end FactorBridge

/-! Module AstraCyclePartner -/


/-! Every even permutation admits a full-cycle partner.
We absorb two transpositions at once. Each of two cycles is cut in two,
then the same transposition rejoins both. See absorb and common_join.
Checked with Lean and Mathlib v4.37.1. -/
namespace CyclePartner
variable {A : Type}

abbrev Bij (f : A  →  A) := Function.Bijective f

private theorem comp_bij (f g : A  →  A) (hf : Bij f) (hg : Bij g) :
    Bij (g ∘ f) := hg.comp hf

def Full (f : A  →  A) : Prop :=
  Bij f ∧ ∀ P : A  →  Prop, (∀ x, P x  →  P (f x))  →  ∀ x y, P x  →  P y

variable [DecidableEq A]

def sw (a b x : A) := if x = a then b else if x = b then a else x
@[simp] theorem left (a b : A) : sw a b a = b := by simp [sw]
@[simp] theorem right (a b : A) : sw a b b = a := by simp [sw]
@[simp] theorem twice (a b x : A) : sw a b (sw a b x) = x := by
  by_cases h : x = a
  · simp [h]
  by_cases k : x = b
  · simp [k]
  simp [sw,h,k]

theorem bij_sw (a b : A) : Bij (sw a b) :=
  ⟨fun x y h => by simpa using congrArg (sw a b) h, fun x => ⟨_,twice a b x⟩⟩

theorem commute {B : Type} [DecidableEq B] {f : A  →  B} (hf : Function.Injective f)
    (a b x : A) : f (sw a b x) = sw (f a) (f b) (f x) := by
  simp [sw,hf.eq_iff,apply_ite f]

private inductive Before (f : A  →  A) (a b : A) : A  →  Prop
  | here : Before f a b a
  | prev (x) : x ≠ b  →  Before f a b (f x)  →  Before f a b x

/-- The two parts are the segments ending at a and b. -/
def Two (g : A  →  A) : Prop :=
  Bij g ∧ ∃ S : A  →  Prop, (∃ x y, S x ∧ ¬ S y) ∧ (∀ x, S (g x) ↔ S x) ∧
    ∀ P : A  →  Prop, (∀ x, P x  →  P (g x))  →  ∀ x y, (S x ↔ S y)  →  P x  →  P y

theorem split_cycle {f : A  →  A} (hf : Full f) {a b : A} (ne : a ≠ b) :
    Two (f ∘ sw a b) := by
  let S := Before f a b
  have sa : S a := .here
  have sb : ¬ S b := by intro h; cases h <;> contradiction
  have back : ∀ x, x ≠ b  →  S (f x)  →  S x := Before.prev
  have front : ∀ x, x ≠ a  →  S x  →  S (f x) := by
    intro x nx hx
    cases hx with
    | here => contradiction
    | prev _ _ h => exact h
  have fb : S (f b) := by
    apply Classical.byContradiction
    intro h
    apply hf.2 (fun x => ¬ S x) _ b a sb sa
    intro x nx hx
    by_cases e : x = b
    · exact h (e ▸ hx)
    exact nx (back x e hx)
  have fa : ¬ S (f a) := by
    intro h
    apply sb
    apply hf.2 S _ a b sa
    intro x hx
    by_cases e : x = a
    · subst x; exact h
    exact front x e hx
  have inv : ∀ x, S (f (sw a b x)) ↔ S x := by
    intro x
    by_cases h : x = a
    · simp [h,sa,fb]
    by_cases k : x = b
    · simp [k,sb,fa]
    simp only [sw,if_neg h,if_neg k]
    exact ⟨back _ k,front _ h⟩
  refine ⟨comp_bij (sw a b) f (bij_sw a b) hf.1,S,⟨a,b,sa,sb⟩,inv,?_⟩
  intro P step x y same hx
  simp only [Function.comp_apply] at step
  -- Restrict P forward x's side. If it includes the endpoint on that
  -- side, add the whole other side, so the two cut ends agree.
  classical
  let Q := fun z => if (S z ↔ S x) then P z else if S x then P a else P b
  have ends : Q a ↔ Q b := by unfold Q; grind
  have closed : ∀ z, Q z  →  Q (f (sw a b z)) := by
    intro z
    have := inv z
    unfold Q
    have := step z
    grind
  have all := hf.2 Q (by
    intro z hz
    have hs : Q (sw a b z) := by unfold sw; grind
    simpa using closed _ hs) x y
  unfold Q at all
  grind

private theorem join {g : A  →  A} {S : A  →  Prop} (hg : Bij g)
    (inv : ∀ x, S (g x) ↔ S x)
    (part : ∀ P : A  →  Prop, (∀ x, P x  →  P (g x))  →  ∀ x y, (S x ↔ S y)  →  P x  →  P y)
    {a b : A} (cross : ¬ (S a ↔ S b)) : Full (g ∘ sw a b) := by
  refine ⟨comp_bij (sw a b) g (bij_sw a b) hg,?_⟩
  intro P step x y hx
  simp only [Function.comp_apply] at step
  have equal : P a ↔ P b := by
    have run (c d : A) (hcd : ¬ (S c ↔ S d)) (pair : c = a ∧ d = b ∨ c = b ∧ d = a) (hc : P (g d)) : P d := by
      have cl : ∀ z, (P z ∧ (S z ↔ S d))  →  P (g z) ∧ (S (g z) ↔ S d) := by
        intro z
        have hz := step z
        unfold sw at hz
        grind
      exact (part _ cl (g d) d (inv d) ⟨hc,inv d⟩).1
    constructor
    · intro h
      exact run a b cross (by simp) (by simpa using step a h)
    · intro h
      exact run b a (by grind) (by simp) (by simpa using step b h)
  have cl : ∀ z, P z  →  P (g z) := by
    intro z hz
    have hs : P (sw a b z) := by unfold sw; grind
    simpa using step _ hs
  have hp := part P cl
  grind

theorem common_join {f g : A  →  A} (hf : Two f) (hg : Two g) :
    ∃ a b, Full (f ∘ sw a b) ∧ Full (g ∘ sw a b) := by
  obtain ⟨bf,S,⟨a,b,sa,sb⟩,sf,pf⟩ := hf
  obtain ⟨bg,T,⟨c,d,tc,td⟩,sg,pg⟩ := hg
  have ex : ∃ x y, ¬ (S x ↔ S y) ∧ ¬ (T x ↔ T y) := by
    by_cases h : T a ↔ T b
    · by_cases k : T a
      · by_cases l : S d
        · exact ⟨b,d,by grind⟩
        · exact ⟨a,d,by grind⟩
      · by_cases l : S c
        · exact ⟨b,c,by grind⟩
        · exact ⟨a,c,by grind⟩
    exact ⟨a,b,by grind⟩
  obtain ⟨x,y,h,k⟩ := ex
  exact ⟨x,y,join bf sf pf h,join bg sg pg k⟩

/-- A swap on the left of a bijection is a swap on the right. -/
theorem pull {f : A  →  A} (hf : Bij f) {a b : A} (ne : a ≠ b) :
    ∃ x y, x ≠ y ∧ sw a b ∘ f = f ∘ sw x y := by
  obtain ⟨x,rfl⟩ := hf.2 a
  obtain ⟨y,rfl⟩ := hf.2 b
  exact ⟨x,y,fun h => ne (congrArg f h),funext fun z => (commute hf.1 x y z).symm⟩

/-- Absorb two left swaps. Undo the second swap on the right of both
permutations, then join the two resulting cuts simultaneously. -/
theorem absorb {g f : A  →  A} (hf : Full f) (h : Full (g ∘ f))
    {a b c d : A} (ab : a ≠ b) (cd : c ≠ d) :
    ∃ p, Full p ∧ Full ((sw c d ∘ sw a b ∘ g) ∘ p) := by
  obtain ⟨x,y,xy,e⟩ := pull h.1 ab
  have k : Two (sw a b ∘ (g ∘ f)) := e.symm ▸ split_cycle h xy
  obtain ⟨u,v,uv,r⟩ := pull k.1 cd
  obtain ⟨i,j,s,t⟩ := common_join (split_cycle hf uv) k
  refine ⟨_,s,?_⟩
  change Full (((sw c d ∘ (sw a b ∘ (g ∘ f))) ∘ sw u v) ∘ sw i j)
  rw [r]
  simpa [Function.comp_def] using t

/-- false denotes an even word, true an odd word. -/
inductive Word : Bool  →  (A  →  A)  →  Prop
  | nil : Word false id
  | cons {p g a b} : a ≠ b  →  Word p g  →  Word (!p) (sw a b ∘ g)

def HasPartner (g : A  →  A) := ∃ p, Full p ∧ Full (g ∘ p)

theorem partner {g f : A  →  A} (hg : Word false g) (hf : Full f) :
    ∃ p, Full p ∧ Full (g ∘ p) := by
  suffices ∀ {b : Bool} {k : A  →  A}, Word b k  → 
      if b then ∀ a c, a ≠ c  →  HasPartner (sw a c ∘ k) else HasPartner k from
    this hg
  intro b k w
  induction w with
  | nil => exact ⟨f,hf,hf⟩
  | @cons b k a c ac _ ih =>
    cases b with
    | true => exact ih a c ac
    | false =>
      change HasPartner k at ih
      obtain ⟨p,hp,hk⟩ := ih
      exact fun _ _ ne => absorb hp hk ac ne

open Equiv Equiv.Perm

/-- Relate the parity of a swap word forward Mathlib's sign. -/
theorem word_sign [Fintype A] (g : Perm A) :
    ∃ b : Bool, Word b g ∧ sign g = if b then -1 else 1 := by
  induction g using swap_induction_on with
  | one => exact ⟨false,.nil,map_one _⟩
  | swap_mul g x y h ih =>
    obtain ⟨b,w,s⟩ := ih
    refine ⟨!b,?_,?_⟩
    · have eq : ⇑(Equiv.swap x y * g) = sw x y ∘ g := by
        funext z
        by_cases hx : g z = x
        · simp [hx]
        by_cases hy : g z = y
        · simp [hy]
        simp [sw,hx,hy,Equiv.swap_apply_of_ne_of_ne hx hy]
      rw [eq]
      exact .cons h w
    · rw [map_mul,sign_swap h,s]
      cases b <;> simp

omit [DecidableEq A] in
theorem full_cycle (f : Perm A) (h : Full f) : f.IsCycleOn Set.univ := by
  refine ⟨Set.bijOn_univ.mpr f.bijective,?_⟩
  intro x _ y _
  exact h.2 (f.SameCycle x) (fun _ hx => hx.apply_right) x y SameCycle.rfl

theorem rotate_full {m : ℕ} (hm : 1  <  m) : Full (finRotate m) := by
  have moved (x : Fin m) : finRotate m x ≠ x := by
    obtain ⟨k, hk⟩ := exists_add_of_le (show 2  ≤  m from hm)
    rw [add_comm] at hk
    subst m
    simp
  refine ⟨(finRotate m).bijective,?_⟩
  intro P step x y hx
  obtain ⟨n,rfl⟩ := ((isCycle_finRotate_of_le hm).sameCycle (moved x) (moved y)).exists_nat_pow_eq
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ',Perm.mul_apply]; exact step _ ih

end CyclePartner

/-- A full-cycle right partner for every even permutation on Fin m. -/
theorem even_perm_cycle_partner :
    ∀ (m : Nat), 1  <  m  →  ∀ g : Equiv.Perm (Fin m), Equiv.Perm.sign g = 1  → 
      ∃ f : Equiv.Perm (Fin m), f.IsCycleOn Set.univ ∧ (g * f).IsCycleOn Set.univ := by
  intro m hm g hg
  obtain ⟨b,w,s⟩ := CyclePartner.word_sign g
  have hb : b = false := by
    cases b with
    | false => rfl
    | true => rw [hg] at s; exact False.elim ((by decide : (1 : ℤˣ) ≠ -1) s)
  subst b
  obtain ⟨p,hp,hgp⟩ := CyclePartner.partner w (CyclePartner.rotate_full hm)
  let f : Equiv.Perm (Fin m) := Equiv.ofBijective p hp.1
  exact ⟨f,CyclePartner.full_cycle f hp,CyclePartner.full_cycle (g * f) hgp⟩


/-! Module N2Final -/


namespace N2Final
theorem orderTwo :
    ∀ k, 2  ≤  k  →  k ≠ 3  →  k ≠ 4  → 
      ∃ w:Nat  →  Fin k, N2Block.IsDeBruijn 2 k w ∧
      ∀ s L (a b:Fin k), L  ≤  k^2  →  N2Block.occ w a s L  ≤  N2Block.occ w b s L+2 :=
  N2Conditional.orderTwo (FactorBridge.remaining even_perm_cycle_partner)

theorem H2 :
    ∀ k, 5  ≤  k  → 
      ∃ w:Nat  →  Fin k, N2Block.IsDeBruijn 2 k w ∧
      ∀ s L (a b:Fin k), L  ≤  k^2  →  N2Block.occ w a s L  ≤  N2Block.occ w b s L+2 := by
  intro k hk
  exact orderTwo k (by omega) (by omega) (by omega)
end N2Final


theorem OMA.solution : OMA.R_de_bruijn_minimum_discrepancy_R1.H2 := by
  exact N2Final.H2

