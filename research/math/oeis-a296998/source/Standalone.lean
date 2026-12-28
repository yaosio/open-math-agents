import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-! Credit: @yaosio (assisted by Sadie and one helper). Explicit rectangular counting proof, signed recurrence and generating function. Prior formula credited to OEIS A296998. -/

-- Module Incidence
section

open Finset

namespace GridIncidence

/-- Count good four-sets by double counting forbidden-triple/four-set incidences.
The additive form is valid also when incidence count exceeds the number of four-sets. -/
theorem count_good {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (hB : ∀ T ∈ B, T.card = 3)
    (hcap : ∀ Q ∈ (univ : Finset V).powersetCard 4,
      (B.filter (· ⊆ Q)).card ≤ 2) :
    (((univ : Finset V).powersetCard 4).filter
      (fun Q => (B.filter (· ⊆ Q)).card = 0)).card +
      B.card * (Fintype.card V - 3) =
    (Fintype.card V).choose 4 +
      (((univ : Finset V).powersetCard 4).filter
        (fun Q => (B.filter (· ⊆ Q)).card = 2)).card := by
  classical
  let U := (univ : Finset V).powersetCard 4
  let c (Q : Finset V) := (B.filter (· ⊆ Q)).card
  have hcount : (∑ Q ∈ U, c Q) = B.card * (Fintype.card V - 3) := by
    have hd := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := B) (t := U) (fun T Q : Finset V => T ⊆ Q)
    calc
      (∑ Q ∈ U, c Q) = ∑ T ∈ B, (U.filter (T ⊆ ·)).card := hd.symm
      _ = ∑ _T ∈ B, (Fintype.card V - 3) := by
        apply sum_congr rfl
        intro T ht
        dsimp [U]
        rw [card_filter_powersetCard_subset T univ 4 (subset_univ T)
          (by rw [hB T ht]; decide), hB T ht, card_univ]
        simp
      _ = _ := by simp
  have hsum : (U.filter (fun Q => c Q = 0)).card + (∑ Q ∈ U, c Q) =
      U.card + (U.filter (fun Q => c Q = 2)).card := by
    simp_rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro Q hQ
    have hc : c Q ≤ 2 := hcap Q hQ
    interval_cases h : c Q <;> simp [h]
  change (U.filter (fun Q => c Q = 0)).card + B.card * (Fintype.card V - 3) =
    (Fintype.card V).choose 4 + (U.filter (fun Q => c Q = 2)).card
  rw [← hcount, ← card_univ (α := V), ← card_powersetCard]
  exact hsum

#print axioms count_good
end GridIncidence
end

-- Module Triples
section

open Finset
namespace GridTriples
abbrev Grid (m n : ℕ) := Fin m × Fin n

def horizontal (m n : ℕ) (p q r : Grid m n) : Prop :=
  p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    p.2 = q.2 ∧ q.2 = r.2 ∧ p.1.val + r.1.val = 2 * q.1.val

def vertical (m n : ℕ) (p q r : Grid m n) : Prop :=
  p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    p.1 = q.1 ∧ q.1 = r.1 ∧ p.2.val + r.2.val = 2 * q.2.val

def badTriple (m n : ℕ) (p q r : Grid m n) : Prop :=
  horizontal m n p q r ∨ vertical m n p q r

noncomputable def Bad (m n : ℕ) : Finset (Finset (Grid m n)) := by
  classical
  exact ((univ : Finset (Grid m n)).powersetCard 3).filter
    (fun S => ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, badTriple m n p q r)

noncomputable def H (m n : ℕ) : Finset (Finset (Grid m n)) := by
  classical
  exact ((univ : Finset (Grid m n)).powersetCard 3).filter
    (fun S => ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, horizontal m n p q r)

noncomputable def W (m n : ℕ) : Finset (Finset (Grid m n)) := by
  classical
  exact ((univ : Finset (Grid m n)).powersetCard 3).filter
    (fun S => ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, vertical m n p q r)

def T (d k : ℕ) : ℕ := ∑ t ∈ Icc 1 (d/k), (d-k*t)

private theorem triple_card {α : Type*} [DecidableEq α] {p q r : α}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : ({p,q,r} : Finset α).card = 3 := by
  simp [card_insert_of_notMem, hpq, hpr, hqr]

private theorem eq_triple_of_card {α : Type*} [DecidableEq α] {p q r : α}
    {S : Finset α} (hS : S.card = 3) (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : ({p,q,r} : Finset α) = S := by
  apply eq_of_subset_of_card_le
  · simp [insert_subset, hp, hq, hr]
  · rw [hS, triple_card hpq hpr hqr]

private def Params (m n : ℕ) : Finset (Fin n × (Σ _ : ℕ, ℕ)) :=
  univ ×ˢ (Icc 1 (m/2)).sigma (fun t => range (m-2*t))

private theorem param_ineq {m n : ℕ} {P : Fin n × (Σ _ : ℕ, ℕ)} (h : P ∈ Params m n) :
    0 < P.2.1 ∧ P.2.2 + 2*P.2.1 < m := by
  simp [Params] at h
  omega

private def rowSet {m n : ℕ} (P : Fin n × (Σ _ : ℕ, ℕ)) (h : P ∈ Params m n) :
    Finset (Grid m n) :=
  {(⟨P.2.2, by have := param_ineq h; omega⟩, P.1),
   (⟨P.2.2 + P.2.1, by have := param_ineq h; omega⟩, P.1),
   (⟨P.2.2 + 2*P.2.1, (param_ineq h).2⟩, P.1)}

private theorem rowSet_mem {m n : ℕ} (P : Fin n × (Σ _ : ℕ, ℕ)) (h : P ∈ Params m n) :
    rowSet P h ∈ H m n := by
  classical
  let p : Grid m n := (⟨P.2.2, by have := param_ineq h; omega⟩, P.1)
  let q : Grid m n := (⟨P.2.2+P.2.1, by have := param_ineq h; omega⟩, P.1)
  let r : Grid m n := (⟨P.2.2+2*P.2.1, (param_ineq h).2⟩, P.1)
  have ht := (param_ineq h).1
  have hpq : p ≠ q := by intro e; have := congrArg (fun x : Grid m n => x.1.val) e; simp [p,q] at this; omega
  have hpr : p ≠ r := by intro e; have := congrArg (fun x : Grid m n => x.1.val) e; simp [p,r] at this; omega
  have hqr : q ≠ r := by intro e; have := congrArg (fun x : Grid m n => x.1.val) e; simp [q,r] at this; omega
  change ({p,q,r} : Finset (Grid m n)) ∈ H m n
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,triple_card hpq hpr hqr⟩, p, by simp, q, by simp, r, by simp, ?_⟩
  exact ⟨hpq,hpr,hqr,rfl,rfl,by simp [p,q,r]; omega⟩

private theorem rowSet_inj {m n : ℕ} (P P' : Fin n × (Σ _ : ℕ, ℕ))
    (h : P ∈ Params m n) (h' : P' ∈ Params m n) (eq : rowSet P h = rowSet P' h') : P = P' := by
  have ht := param_ineq h
  have ht' := param_ineq h'
  have p0 : ((⟨P.2.2, by omega⟩, P.1) : Grid m n) ∈ rowSet P' h' := by rw [← eq]; simp [rowSet]
  have q0 : ((⟨P'.2.2, by omega⟩, P'.1) : Grid m n) ∈ rowSet P h := by rw [eq]; simp [rowSet]
  have p1 : ((⟨P.2.2+P.2.1, by omega⟩, P.1) : Grid m n) ∈ rowSet P' h' := by rw [← eq]; simp [rowSet]
  have q1 : ((⟨P'.2.2+P'.2.1, by omega⟩, P'.1) : Grid m n) ∈ rowSet P h := by rw [eq]; simp [rowSet]
  simp only [rowSet, mem_insert, mem_singleton, Prod.mk.injEq, Fin.mk.injEq] at p0 q0 p1 q1
  have hrow : P.1 = P'.1 := by rcases p0 with h|h|h <;> exact h.2
  have hbase : P.2.2 = P'.2.2 := by rcases p0 with h|h|h <;> rcases q0 with j|j|j <;> omega
  have hstep : P.2.1 = P'.2.1 := by rcases p1 with h|h|h <;> rcases q1 with j|j|j <;> omega
  apply Prod.ext hrow
  rcases P with ⟨i,t,a⟩; rcases P' with ⟨j,s,b⟩
  simp only at hstep hbase
  congr

private theorem rowSet_surj {m n : ℕ} (S : Finset (Grid m n)) (hS : S ∈ H m n) :
    ∃ P h, rowSet P h = S := by
  classical
  obtain ⟨hcard, p, hp, q, hq, r, hr, hpq, hpr, hqr, he1, he2, he3⟩ := mem_filter.mp hS
  have hcard' := (mem_powersetCard.mp hcard).2
  have neq : p.1.val ≠ q.1.val := by intro e; exact hpq (Prod.ext (Fin.ext e) he1)
  have pp := p.1.isLt
  have qq := q.1.isLt
  have rr := r.1.isLt
  have make (a b c : Grid m n) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (hab : a.2 = b.2) (hbc : b.2 = c.2)
      (hstep : a.1.val < b.1.val) (hav : a.1.val + c.1.val = 2*b.1.val) :
      ∃ P h, rowSet P h = S := by
    let P : Fin n × (Σ _ : ℕ, ℕ) := (a.2, ⟨b.1.val-a.1.val, a.1.val⟩)
    have hclt := c.1.isLt
    have hP : P ∈ Params m n := by
      simp only [P, Params, mem_product, mem_univ, true_and, mem_sigma, mem_Icc, mem_range]
      omega
    refine ⟨P,hP,?_⟩
    have hneq1 : a ≠ b := by intro e; subst b; omega
    have hneq2 : a ≠ c := by intro e; subst c; omega
    have hneq3 : b ≠ c := by intro e; subst c; omega
    have e1 : ((⟨a.1.val, by have := a.1.isLt; omega⟩, a.2) : Grid m n) = a := by simp
    have e2 : ((⟨a.1.val+(b.1.val-a.1.val), by have := b.1.isLt; omega⟩, a.2) : Grid m n) = b := by
      apply Prod.ext
      · apply Fin.ext; change a.1.val + (b.1.val-a.1.val) = b.1.val; omega
      · exact hab
    have e3 : ((⟨a.1.val+2*(b.1.val-a.1.val), by omega⟩, a.2) : Grid m n) = c := by
      apply Prod.ext
      · apply Fin.ext; change a.1.val + 2*(b.1.val-a.1.val) = c.1.val; omega
      · exact hab.trans hbc
    simpa only [rowSet, P, e1,e2,e3] using eq_triple_of_card hcard' ha hb hc hneq1 hneq2 hneq3
  by_cases h : p.1.val < q.1.val
  · exact make p q r hp hq hr he1 he2 h he3
  · exact make r q p hr hq hp he2.symm he1.symm (by omega) (by omega)

theorem card_horizontal (m n : ℕ) : (H m n).card = n*T m 2 := by
  calc
    (H m n).card = (Params m n).card := (card_bij rowSet rowSet_mem
      (fun P h P' h' eq => rowSet_inj P P' h h' eq) rowSet_surj).symm
    _ = _ := by simp [Params, T, card_sigma]

theorem mem_Bad_iff {m n : ℕ} {S : Finset (Grid m n)} :
    S ∈ Bad m n ↔ S.card = 3 ∧ ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, badTriple m n p q r := by
  classical simp [Bad]

theorem mem_H_iff {m n : ℕ} {S : Finset (Grid m n)} :
    S ∈ H m n ↔ S.card = 3 ∧ ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, horizontal m n p q r := by
  classical simp [H]

theorem mem_W_iff {m n : ℕ} {S : Finset (Grid m n)} :
    S ∈ W m n ↔ S.card = 3 ∧ ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, vertical m n p q r := by
  classical simp [W]

theorem card_vertical (m n : ℕ) : (W m n).card = m*T n 2 := by
  classical
  let e : Grid m n ≃ Grid n m := Equiv.prodComm _ _
  have he (p q r : Grid m n) :
      vertical m n p q r ↔ horizontal n m (e p) (e q) (e r) := by
    simp [horizontal, vertical, e]
  have hc : (W m n).card = (H n m).card := by
    apply card_bijective e.finsetCongr e.finsetCongr.bijective
    intro S
    rw [mem_W_iff,mem_H_iff,Equiv.finsetCongr_apply,card_map]
    constructor
    · rintro ⟨hcard,p,hp,q,hq,r,hr,hv⟩
      exact ⟨hcard,e p,mem_map_of_mem _ hp,e q,mem_map_of_mem _ hq,
        e r,mem_map_of_mem _ hr,(he p q r).mp hv⟩
    · rintro ⟨hcard,p,hp,q,hq,r,hr,hh⟩
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hp
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hq
      obtain ⟨c,hc,rfl⟩ := mem_map.mp hr
      exact ⟨hcard,a,ha,b,hb,c,hc,(he a b c).mpr hh⟩
  rw [hc,card_horizontal]

theorem bad_union (m n : ℕ) : Bad m n = H m n ∪ W m n := by
  classical
  ext S
  simp only [mem_Bad_iff,mem_union,mem_H_iff,mem_W_iff,badTriple]
  constructor
  · rintro ⟨h,p,hp,q,hq,r,hr,hh|hw⟩
    · exact Or.inl ⟨h,p,hp,q,hq,r,hr,hh⟩
    · exact Or.inr ⟨h,p,hp,q,hq,r,hr,hw⟩
  · rintro (⟨h,p,hp,q,hq,r,hr,hh⟩|⟨h,p,hp,q,hq,r,hr,hw⟩)
    · exact ⟨h,p,hp,q,hq,r,hr,Or.inl hh⟩
    · exact ⟨h,p,hp,q,hq,r,hr,Or.inr hw⟩

theorem disjoint_axes (m n : ℕ) : Disjoint (H m n) (W m n) := by
  classical
  apply disjoint_left.mpr
  intro S hs ht
  obtain ⟨hcard,p,hp,q,hq,r,hr,hpq,hpr,hqr,h1,h2,_⟩ := mem_H_iff.mp hs
  obtain ⟨_,a,ha,b,hb,c,hc,hab,hac,hbc,v1,v2,_⟩ := mem_W_iff.mp ht
  have eqS := eq_triple_of_card hcard ha hb hc hab hac hbc
  have same (x : Grid m n) (hx : x ∈ S) : x.1 = a.1 := by
    rw [← eqS] at hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with e|e|e
    · rw [e]
    · rw [e,← v1]
    · rw [e,← v2,← v1]
  exact hpq (Prod.ext ((same p hp).trans (same q hq).symm) h1)

theorem card_bad (m n : ℕ) : (Bad m n).card = n*T m 2 + m*T n 2 := by
  classical rw [bad_union,card_union_of_disjoint (disjoint_axes m n),card_horizontal,card_vertical]

#print axioms card_horizontal
#print axioms card_bad
end GridTriples
end

-- Module LineGeometry
section

open Finset
namespace GridGeometry

abbrev Point (m n : ℕ) := Fin m × Fin n
def Horizontal {m n : ℕ} (s : Finset (Point m n)) : Prop :=
  ∃ y : Fin n, ∀ p ∈ s, p.2 = y
def Vertical {m n : ℕ} (s : Finset (Point m n)) : Prop :=
  ∃ x : Fin m, ∀ p ∈ s, p.1 = x

theorem mixed_small {m n : ℕ} {s t : Finset (Point m n)}
    (hs : Horizontal s) (ht : Vertical t) : (s ∩ t).card ≤ 1 := by
  obtain ⟨y,hy⟩ := hs
  obtain ⟨x,hx⟩ := ht
  rw [Finset.card_le_one]
  intro a ha b hb
  apply Prod.ext
  · exact (hx a (mem_inter.mp ha).2).trans (hx b (mem_inter.mp hb).2).symm
  · exact (hy a (mem_inter.mp ha).1).trans (hy b (mem_inter.mp hb).1).symm

theorem intersection_two {α : Type*} [DecidableEq α] {s t q : Finset α}
    (hs : s.card = 3) (ht : t.card = 3) (hq : q.card = 4)
    (hsub : s ⊆ q) (htsub : t ⊆ q) : 2 ≤ (s ∩ t).card := by
  have h := card_union_add_card_inter s t
  have h2 := card_le_card (union_subset hsub htsub)
  omega

theorem union_eq {α : Type*} [DecidableEq α] {s t q : Finset α}
    (hs : s.card = 3) (ht : t.card = 3) (hq : q.card = 4)
    (hsub : s ⊆ q) (htsub : t ⊆ q) (hne : s ≠ t) : s ∪ t = q := by
  have h : s ∪ t ⊆ q := union_subset hsub htsub
  apply eq_of_subset_of_card_le h
  by_contra hlt
  have hle : (s ∪ t).card ≤ 3 := by omega
  have eqs : s = s ∪ t := eq_of_subset_of_card_le subset_union_left (by omega)
  have eqt : t = s ∪ t := eq_of_subset_of_card_le subset_union_right (by omega)
  exact hne (eqs.trans eqt.symm)

theorem two_lines {m n : ℕ} {s t q : Finset (Point m n)}
    (hs : s.card = 3) (ht : t.card = 3) (hq : q.card = 4)
    (hsub : s ⊆ q) (htsub : t ⊆ q) (hne : s ≠ t)
    (h1 : Horizontal s ∨ Vertical s) (h2 : Horizontal t ∨ Vertical t) :
    Horizontal q ∨ Vertical q := by
  have hi := intersection_two hs ht hq hsub htsub
  have hu := union_eq hs ht hq hsub htsub hne
  rcases h1 with ⟨y,hy⟩ | ⟨x,hx⟩
  · rcases h2 with ⟨z,hz⟩ | hv
    · have hn : (s ∩ t).Nonempty := card_pos.mp (by omega)
      obtain ⟨p,hp⟩ := hn
      have he := (hy p (mem_inter.mp hp).1).symm.trans (hz p (mem_inter.mp hp).2)
      subst z
      left; use y
      intro p hp
      rw [← hu,mem_union] at hp
      exact hp.elim (hy p) (hz p)
    · have := mixed_small ⟨y,hy⟩ hv
      omega
  · rcases h2 with hh | ⟨z,hz⟩
    · have h := mixed_small hh ⟨x,hx⟩
      rw [inter_comm] at h
      omega
    · have hn : (s ∩ t).Nonempty := card_pos.mp (by omega)
      obtain ⟨p,hp⟩ := hn
      have he := (hx p (mem_inter.mp hp).1).symm.trans (hz p (mem_inter.mp hp).2)
      subst z
      right; use x
      intro p hp
      rw [← hu,mem_union] at hp
      exact hp.elim (hx p) (hz p)

#print axioms two_lines
end GridGeometry
end

-- Module OrderedLine
section

open Finset
namespace GridGeometry

/-- Four collinear grid points have an increasing-coordinate enumeration. -/
theorem horizontal_order {m n : ℕ} (Q : Finset (Fin m × Fin n))
    (hQ : Q.card = 4) (y : Fin n) (hy : ∀ p ∈ Q, p.2 = y) :
    ∃ f : Fin 4 → Fin m, StrictMono f ∧
      Q = (univ : Finset (Fin 4)).image (fun i => (f i, y)) := by
  classical
  let S := Q.image Prod.fst
  have hS : S.card = 4 := by
    rw [← hQ]
    apply card_image_iff.mpr
    intro a ha b hb h
    exact Prod.ext h ((hy a ha).trans (hy b hb).symm)
  let g := S.orderIsoOfFin hS
  let f : Fin 4 → Fin m := fun i => (g i).val
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    exact g.strictMono hij
  · ext p
    constructor
    · intro hp
      have hmem : p.1 ∈ S := mem_image.mpr ⟨p,hp,rfl⟩
      apply mem_image.mpr
      refine ⟨g.symm ⟨p.1,hmem⟩, mem_univ _, ?_⟩
      apply Prod.ext
      · change (g (g.symm ⟨p.1,hmem⟩)).val = p.1
        rw [g.apply_symm_apply]
      · exact (hy p hp).symm
    · intro hp
      obtain ⟨i,_,he⟩ := mem_image.mp hp
      have hi : f i ∈ S := (g i).property
      obtain ⟨q,hq,heq⟩ := mem_image.mp hi
      have hqp : q = p := Prod.ext (heq.trans (congrArg Prod.fst he))
        ((hy q hq).trans (congrArg Prod.snd he))
      rwa [← hqp] 

end GridGeometry
end

-- Module FourSubsets
section
open Finset
namespace GridGeometry

theorem erase_choices {α : Type*} [DecidableEq α] (e : Fin 4 ↪ α) :
    (univ.map e : Finset α).powersetCard 3 =
      (univ : Finset (Fin 4)).image (fun i => (univ.map e).erase (e i)) := by
  ext T
  simp only [mem_powersetCard, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hsub,hcard⟩
    have hc : (univ.map e : Finset α).card = 4 := by simp
    have hn : ¬ (univ.map e : Finset α) ⊆ T := by
      intro h
      have := card_le_card h
      omega
    obtain ⟨a, ha, hnot⟩ := not_subset.mp hn
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    use i
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      apply mem_erase.mpr
      exact ⟨fun he => hnot (he ▸ hx), hsub hx⟩
    · rw [card_erase_of_mem (mem_map.mpr ⟨i,mem_univ _,rfl⟩),hc,hcard]
  · rintro ⟨i,rfl⟩
    exact ⟨erase_subset _ _, by rw [card_erase_of_mem (mem_map.mpr ⟨i,mem_univ _,rfl⟩)]; simp⟩

theorem erase_injective {α : Type*} [DecidableEq α] (e : Fin 4 ↪ α) :
    Function.Injective (fun i => (univ.map e : Finset α).erase (e i)) := by
  intro i j h
  by_contra hne
  have hmem : e i ∈ (univ.map e : Finset α).erase (e j) :=
    mem_erase.mpr ⟨fun hh => hne (e.injective hh), mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  change (univ.map e).erase (e i) = (univ.map e).erase (e j) at h
  rw [← h] at hmem
  exact (notMem_erase _ _) hmem

theorem count_erase_choices {α : Type*} [DecidableEq α]
    (e : Fin 4 ↪ α) (P : Finset α → Prop) [DecidablePred P] :
    (((univ.map e : Finset α).powersetCard 3).filter P).card =
      ((univ : Finset (Fin 4)).filter (fun i => P ((univ.map e).erase (e i)))).card := by
  rw [erase_choices, filter_image, card_image_of_injective _ (erase_injective e)]

#print axioms count_erase_choices
end GridGeometry
end

-- Module IndexAP
section
open Finset
namespace GridGeometry

def indexAP {m : ℕ} (f : Fin 4 → Fin m) (i : Fin 4) : Prop :=
  ∃ a b c : Fin 4, a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  (f a).val + (f c).val = 2*(f b).val

def targetAP {m : ℕ} (f : Fin 4 → Fin m) (i : Fin 4) : Prop :=
  if i = 0 then (f 1).val + (f 3).val = 2*(f 2).val else
  if i = 1 then (f 0).val + (f 3).val = 2*(f 2).val else
  if i = 2 then (f 0).val + (f 3).val = 2*(f 1).val else
  (f 0).val + (f 2).val = 2*(f 1).val

theorem indexAP_iff {m : ℕ} (f : Fin 4 → Fin m) (hf : StrictMono f) (i : Fin 4) :
    indexAP f i ↔ targetAP f i := by
  have h01 := hf (show (0:Fin 4)<1 by decide)
  have h12 := hf (show (1:Fin 4)<2 by decide)
  have h23 := hf (show (2:Fin 4)<3 by decide)
  change (f 0).val < (f 1).val at h01
  change (f 1).val < (f 2).val at h12
  change (f 2).val < (f 3).val at h23
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,hab,hac,hbc,h⟩
    fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp_all [targetAP] <;> omega
  · intro h
    fin_cases i
    · exact ⟨1,2,3,by decide,by decide,by decide,by decide,by decide,by decide,by simpa [targetAP] using h⟩
    · exact ⟨0,2,3,by decide,by decide,by decide,by decide,by decide,by decide,by simpa [targetAP] using h⟩
    · exact ⟨0,1,3,by decide,by decide,by decide,by decide,by decide,by decide,by simpa [targetAP] using h⟩
    · exact ⟨0,1,2,by decide,by decide,by decide,by decide,by decide,by decide,by simpa [targetAP] using h⟩

noncomputable def countIndex {m : ℕ} (f : Fin 4 → Fin m) : ℕ := by
  classical exact (univ.filter (targetAP f)).card

theorem countIndex_eq {m : ℕ} (f : Fin 4 → Fin m) :
    countIndex f =
    (if (f 1).val + (f 3).val = 2*(f 2).val then 1 else 0) +
    (if (f 0).val + (f 3).val = 2*(f 2).val then 1 else 0) +
    (if (f 0).val + (f 3).val = 2*(f 1).val then 1 else 0) +
    (if (f 0).val + (f 2).val = 2*(f 1).val then 1 else 0) := by
  classical
  simp only [countIndex,card_eq_sum_ones,sum_filter,Fin.sum_univ_succ,targetAP]
  simp [Nat.add_assoc]

theorem countIndex_le {m : ℕ} (f : Fin 4 → Fin m) (hf : StrictMono f) :
    countIndex f ≤ 2 := by
  have h01 := hf (show (0:Fin 4)<1 by decide)
  have h12 := hf (show (1:Fin 4)<2 by decide)
  have h23 := hf (show (2:Fin 4)<3 by decide)
  change (f 0).val < (f 1).val at h01
  change (f 1).val < (f 2).val at h12
  change (f 2).val < (f 3).val at h23
  rw [countIndex_eq]
  split_ifs <;> omega

theorem countIndex_two {m : ℕ} (f : Fin 4 → Fin m) (hf : StrictMono f) :
    countIndex f = 2 ↔
    ∃ t : ℕ, 0<t ∧ (
      ((f 1).val = (f 0).val+t ∧ (f 2).val = (f 0).val+2*t ∧ (f 3).val = (f 0).val+3*t) ∨
      ((f 1).val = (f 0).val+t ∧ (f 2).val = (f 0).val+2*t ∧ (f 3).val = (f 0).val+4*t) ∨
      ((f 1).val = (f 0).val+2*t ∧ (f 2).val = (f 0).val+3*t ∧ (f 3).val = (f 0).val+4*t)) := by
  have h01 := hf (show (0:Fin 4)<1 by decide)
  have h12 := hf (show (1:Fin 4)<2 by decide)
  have h23 := hf (show (2:Fin 4)<3 by decide)
  change (f 0).val < (f 1).val at h01
  change (f 1).val < (f 2).val at h12
  change (f 2).val < (f 3).val at h23
  rw [countIndex_eq]
  constructor
  · intro h
    use (f 2).val-(f 1).val
    split_ifs at h <;> omega
  · rintro ⟨t,ht,h|h|h⟩ <;> split_ifs <;> omega

#print axioms indexAP_iff
#print axioms countIndex_two
end GridGeometry
end

-- Module Doubles
section

open Finset GridTriples
namespace GridDoubles

def span (c : Fin 3) : ℕ := if c = 0 then 3 else 4
def off1 (c : Fin 3) : ℕ := if c = 2 then 2 else 1
def off2 (c : Fin 3) : ℕ := if c = 2 then 3 else 2

private theorem offsets (c : Fin 3) : 0 < off1 c ∧ off1 c < off2 c ∧ off2 c < span c := by
  fin_cases c <;> decide

/-- The three gap patterns are `(t,t,t)`, `(t,t,2t)`, `(2t,t,t)`. -/
def rowSet {m n : ℕ} (y : Fin n) (c : Fin 3) (t s : ℕ) (h : s+span c*t<m) :
    Finset (Grid m n) :=
  {(⟨s, by omega⟩,y),
   (⟨s+off1 c*t, by have ho := offsets c; have := Nat.mul_le_mul_right t (ho.2.1.le.trans ho.2.2.le); omega⟩,y),
   (⟨s+off2 c*t, by have ho := offsets c; have := Nat.mul_le_mul_right t ho.2.2.le; omega⟩,y),
   (⟨s+span c*t,h⟩,y)}

private def Params (m n : ℕ) : Finset (Fin n × (Σ _ : Fin 3, Σ _ : ℕ, ℕ)) :=
  univ ×ˢ (univ : Finset (Fin 3)).sigma (fun c => (Icc 1 (m/span c)).sigma (fun t => range (m-span c*t)))

private theorem mem_params_iff {m n : ℕ} (y : Fin n) (c : Fin 3) (t s : ℕ) :
    (y,⟨c,⟨t,s⟩⟩) ∈ Params m n ↔ 0<t ∧ s+span c*t<m := by
  fin_cases c <;> simp [Params,span] <;> omega

private def rowMap {m n : ℕ} (p : (Params m n)) : Finset (Grid m n) :=
  rowSet p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
    ((mem_params_iff _ _ _ _).mp p.2).2

def RowDoubles (m n : ℕ) : Finset (Finset (Grid m n)) :=
  (Params m n).attach.image rowMap

theorem mem_RowDoubles_iff {m n : ℕ} {Q : Finset (Grid m n)} :
    Q ∈ RowDoubles m n ↔ ∃ (y : Fin n) (c : Fin 3) (t s : ℕ)
      (_ht : 0<t) (h : s+span c*t<m), rowSet y c t s h = Q := by
  constructor
  · intro h
    obtain ⟨⟨⟨y,c,t,s⟩,hp⟩,_,he⟩ := mem_image.mp h
    refine ⟨y,c,t,s,(mem_params_iff _ _ _ _).mp hp |>.1, (mem_params_iff _ _ _ _).mp hp |>.2,he⟩
  · rintro ⟨y,c,t,s,ht,hs,rfl⟩
    exact mem_image.mpr ⟨⟨(y,⟨c,⟨t,s⟩⟩),(mem_params_iff _ _ _ _).mpr ⟨ht,hs⟩⟩,mem_attach _ _,rfl⟩

private theorem sorted_four {a b c d : ℕ} (hab : a<b) (hbc : b<c) (hcd : c<d) :
    ({a,b,c,d} : Finset ℕ).sort = [a,b,c,d] := by
  have hn : ([a,b,c,d] : List ℕ).Nodup := by simp [ne_of_lt hab,ne_of_lt hbc,ne_of_lt hcd,
    ne_of_lt (hab.trans hbc),ne_of_lt (hbc.trans hcd),ne_of_lt (hab.trans (hbc.trans hcd))]
  have hp : ([a,b,c,d] : List ℕ).Pairwise (· ≤ ·) := by simp; omega
  simpa using (List.toFinset_sort (r := (· ≤ ·)) hn).mpr hp

private theorem rowSet_coords {m n : ℕ} (y : Fin n) (c : Fin 3) (t s : ℕ) (h : s+span c*t<m) :
    (rowSet y c t s h).image (fun p : Grid m n => p.1.val) =
      {s,s+off1 c*t,s+off2 c*t,s+span c*t} := by
  simp [rowSet, image_insert]

private theorem rowSet_sort {m n : ℕ} (y : Fin n) (c : Fin 3) (t s : ℕ)
    (ht : 0<t) (h : s+span c*t<m) :
    ((rowSet y c t s h).image (fun p : Grid m n => p.1.val)).sort =
      [s,s+off1 c*t,s+off2 c*t,s+span c*t] := by
  rw [rowSet_coords]
  apply sorted_four <;> fin_cases c <;> simp [off1,off2,span] <;> omega

private theorem rowSet_unique {m n : ℕ} (y y' : Fin n) (c c' : Fin 3) (t t' s s' : ℕ)
    (ht : 0<t) (ht' : 0<t') (h : s+span c*t<m) (h' : s'+span c'*t'<m)
    (he : rowSet y c t s h = rowSet y' c' t' s' h') :
    y=y' ∧ c=c' ∧ t=t' ∧ s=s' := by
  have hmem : ((⟨s, by omega⟩,y) : Grid m n) ∈ rowSet y' c' t' s' h' := by rw [← he]; simp [rowSet]
  have hy : y=y' := by
    simp only [rowSet, mem_insert, mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with hh|hh|hh|hh <;> exact hh.2
  have heq := congrArg (fun Q : Finset (Grid m n) => (Q.image (fun p => p.1.val)).sort) he
  rw [rowSet_sort y c t s ht h, rowSet_sort y' c' t' s' ht' h'] at heq
  simp only [List.cons.injEq, and_true] at heq
  refine ⟨hy,?_⟩
  fin_cases c <;> fin_cases c' <;> simp [off1,off2,span] at heq ⊢ <;> omega

theorem card_RowDoubles (m n : ℕ) : (RowDoubles m n).card = n*(T m 3+2*T m 4) := by
  have inj : Function.Injective (rowMap (m := m) (n := n)) := by
    rintro ⟨⟨y,c,t,s⟩,hp⟩ ⟨⟨y',c',t',s'⟩,hp'⟩ h
    have ht := (mem_params_iff _ _ _ _).mp hp
    have ht' := (mem_params_iff _ _ _ _).mp hp'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := rowSet_unique y y' c c' t t' s s' ht.1 ht'.1 ht.2 ht'.2 h
    rfl
  rw [RowDoubles,card_image_of_injective _ inj,card_attach]
  simp [Params, card_sigma,T, Fin.sum_univ_three,span]
  omega

#print axioms mem_RowDoubles_iff
#print axioms card_RowDoubles
end GridDoubles
end

-- Module Formula
section

namespace GridCount

/-- Gaps between four strictly ordered points. Each Boolean denotes one AP. -/
def apCount (u v w : ℕ) : ℕ :=
  (if u = v then 1 else 0) + (if v = w then 1 else 0) +
  (if u = v+w then 1 else 0) + (if u+v = w then 1 else 0)

theorem two_aps {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    apCount u v w = 2 ↔
      (u = v ∧ v = w) ∨ (u = v ∧ w = 2*u) ∨ (v = w ∧ u = 2*v) := by
  unfold apCount
  split_ifs <;> omega

theorem at_most_two {u v w : ℕ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    apCount u v w ≤ 2 := by
  unfold apCount
  split_ifs <;> omega

/-- Twenty-four times the OEIS closed-form count, in a factored periodic form. -/
def scaled (n : ℕ) : ℤ :=
  let x : ℤ := n
  x^8-6*x^6-12*x^5+35*x^4+56*x^3-150*x^2 +
    (if n%3 = 0 then 0 else 16*x) +
    (if n%4 = 2 then 48*x else 0) +
    (if n%2 = 1 then -12*x^3+72*x else 0)

def poly (x : ℤ) : ℤ :=
  x^8-6*x^6-12*x^5+35*x^4+56*x^3-150*x^2

/-- Signed recurrence operator written in forward-shift form. -/
def recurrence (f : ℕ → ℤ) (m : ℕ) : ℤ :=
  f (m+21) - 3*f (m+20) + f (m+19) + 3*f (m+18) -
  f (m+17) + 3*f (m+16) - 8*f (m+15) +
  2*f (m+13) + 2*f (m+12) + 10*f (m+11) -
  10*f (m+10) - 2*f (m+9) - 2*f (m+8) +
  8*f (m+6) - 3*f (m+5) + f (m+4) - 3*f (m+3) -
  f (m+2) + 3*f (m+1) - f m

theorem recurrence_add (f g : ℕ → ℤ) (m : ℕ) :
    recurrence (fun n => f n + g n) m = recurrence f m + recurrence g m := by
  unfold recurrence; ring

theorem poly_recurrence (m : ℕ) : recurrence (fun n => poly n) m = 0 := by
  simp only [recurrence, poly, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem periodic3_recurrence (m : ℕ) :
    recurrence (fun n => if n%3 = 0 then 0 else 16*(n:ℤ)) m = 0 := by
  unfold recurrence
  have h : m%3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases hq : m%3 <;>
    simp only [Nat.add_mod m, Nat.reduceMod, hq, Nat.cast_add, Nat.cast_ofNat]
  all_goals norm_num <;> ring

theorem periodic4_recurrence (m : ℕ) :
    recurrence (fun n => if n%4 = 2 then 48*(n:ℤ) else 0) m = 0 := by
  unfold recurrence
  have h : m%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hq : m%4 <;>
    simp only [Nat.add_mod m, Nat.reduceMod, hq, Nat.cast_add, Nat.cast_ofNat]
  all_goals norm_num <;> ring

theorem periodic2_recurrence (m : ℕ) :
    recurrence (fun n => if n%2 = 1 then -12*(n:ℤ)^3+72*(n:ℤ) else 0) m = 0 := by
  unfold recurrence
  have h : m%2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases hq : m%2 <;>
    simp only [Nat.add_mod m, Nat.reduceMod, hq, Nat.cast_add, Nat.cast_ofNat]
  all_goals norm_num <;> ring

theorem scaled_recurrence (m : ℕ) : recurrence scaled m = 0 := by
  change recurrence (fun n => ((poly n + (if n%3 = 0 then 0 else 16*(n:ℤ))) +
    (if n%4 = 2 then 48*(n:ℤ) else 0)) +
    (if n%2 = 1 then -12*(n:ℤ)^3+72*(n:ℤ) else 0)) m = 0
  rw [recurrence_add, recurrence_add, recurrence_add,
    poly_recurrence, periodic3_recurrence, periodic4_recurrence, periodic2_recurrence]
  norm_num

/-- Twice the number of positive-step patterns of span d t. -/
def twiceSum (n d : ℕ) : ℤ :=
  let q : ℤ := ((n/d : ℕ) : ℤ)
  2*q*n - d*q*(q+1)

def countedScaled (n : ℕ) : ℤ :=
  let x : ℤ := n
  x^2*(x^2-1)*(x^2-2)*(x^2-3) -
    24*x*(twiceSum n 2*(x^2-3)-twiceSum n 3-2*twiceSum n 4)

theorem counted_scaled (n : ℕ) : countedScaled n = scaled n := by
  have hh : n % 12 < 12 := Nat.mod_lt _ (by decide)
  interval_cases h : n%12 <;>
    have h0 : n = 12*(n/12) + n%12 := by omega
  all_goals
    have h2 : n/2 = 6*(n/12) + (n%12)/2 := by omega
    have h3 : n/3 = 4*(n/12) + (n%12)/3 := by omega
    have h4 : n/4 = 3*(n/12) + (n%12)/4 := by omega
    have r2 : n%2 = (n%12)%2 := by omega
    have r3 : n%3 = (n%12)%3 := by omega
    have r4 : n%4 = (n%12)%4 := by omega
    simp only [countedScaled, scaled, twiceSum]
    rw [h2,h3,h4,r2,r3,r4,h]
    rw [h] at h0
    generalize hq : n/12 = q at *
    rw [h0]
    norm_num <;> ring

#print axioms counted_scaled
#print axioms two_aps
#print axioms at_most_two
#print axioms scaled_recurrence
end GridCount
end

-- Module AxisCount
section
open Finset GridTriples

namespace GridGeometry
noncomputable section
open scoped Classical

def countBad {m n : ℕ} (Q : Finset (Grid m n)) : ℕ :=
  ((Bad m n).filter (· ⊆ Q)).card

theorem bad_lines {m n : ℕ} {S : Finset (Grid m n)} (hS : S ∈ Bad m n) :
    Horizontal S ∨ Vertical S := by
  obtain ⟨hc,p,hp,q,hq,r,hr,h⟩ := mem_Bad_iff.mp hS
  have eqS (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : ({p,q,r} : Finset (Grid m n)) = S := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset,hp,hq,hr]
    · rw [hc]
      simp [hpq,hpr,hqr,card_insert_of_notMem]
  rcases h with ⟨hpq,hpr,hqr,h1,h2,_⟩|⟨hpq,hpr,hqr,h1,h2,_⟩
  · left; use p.2
    rw [← eqS hpq hpr hqr]
    simp [h1,h2]
  · right; use p.1
    rw [← eqS hpq hpr hqr]
    simp [h1,h2]

theorem countBad_gt_one_line {m n : ℕ} (Q : Finset (Grid m n))
    (hQ : Q.card = 4) (h : 1 < countBad Q) : Horizontal Q ∨ Vertical Q := by
  unfold countBad at h
  obtain ⟨s,hs,t,ht,hne⟩ := one_lt_card.mp h
  obtain ⟨hsB,hsQ⟩ := mem_filter.mp hs
  obtain ⟨htB,htQ⟩ := mem_filter.mp ht
  exact two_lines (mem_Bad_iff.mp hsB).1 (mem_Bad_iff.mp htB).1 hQ hsQ htQ hne
    (bad_lines hsB) (bad_lines htB)

def rowEmbed {m n : ℕ} (f : Fin 4 → Fin m) (hf : StrictMono f) (y : Fin n) :
    Fin 4 ↪ Grid m n :=
  ⟨fun i => (f i,y),fun _ _ h => hf.injective (congrArg Prod.fst h)⟩

theorem row_index {m n : ℕ} (f : Fin 4 → Fin m) (hf : StrictMono f) (y : Fin n) (i : Fin 4) :
    (∃ p ∈ (univ.map (rowEmbed f hf y)).erase (rowEmbed f hf y i),
     ∃ q ∈ (univ.map (rowEmbed f hf y)).erase (rowEmbed f hf y i),
     ∃ r ∈ (univ.map (rowEmbed f hf y)).erase (rowEmbed f hf y i),
       badTriple m n p q r) ↔ targetAP f i := by
  rw [← indexAP_iff f hf]
  have he (a b : Fin 4) : rowEmbed f hf y a ≠ rowEmbed f hf y b ↔ a ≠ b := by
    exact not_congr (rowEmbed f hf y).injective.eq_iff
  constructor
  · rintro ⟨p,hp,q,hq,r,hr,h⟩
    obtain ⟨hpne,hp⟩ := mem_erase.mp hp
    obtain ⟨hqne,hq⟩ := mem_erase.mp hq
    obtain ⟨hrne,hr⟩ := mem_erase.mp hr
    obtain ⟨a,_,rfl⟩ := mem_map.mp hp
    obtain ⟨b,_,rfl⟩ := mem_map.mp hq
    obtain ⟨c,_,rfl⟩ := mem_map.mp hr
    refine ⟨a,b,c,(he _ _).mp hpne,(he _ _).mp hqne,(he _ _).mp hrne,?_⟩
    rcases h with ⟨hab,hac,hbc,_,_,eq⟩|⟨hab,_,_,eq,_,_⟩
    · exact ⟨(he _ _).mp hab,(he _ _).mp hac,(he _ _).mp hbc,eq⟩
    · exact False.elim (hab (Prod.ext eq rfl))
  · rintro ⟨a,b,c,ha,hb,hc,hab,hac,hbc,eq⟩
    refine ⟨rowEmbed f hf y a,mem_erase.mpr ⟨(he _ _).mpr ha,mem_map.mpr ⟨a,mem_univ _,rfl⟩⟩,
      rowEmbed f hf y b,mem_erase.mpr ⟨(he _ _).mpr hb,mem_map.mpr ⟨b,mem_univ _,rfl⟩⟩,
      rowEmbed f hf y c,mem_erase.mpr ⟨(he _ _).mpr hc,mem_map.mpr ⟨c,mem_univ _,rfl⟩⟩,?_⟩
    exact Or.inl ⟨(he _ _).mpr hab,(he _ _).mpr hac,(he _ _).mpr hbc,rfl,rfl,eq⟩

theorem row_count {m n : ℕ} (f : Fin 4 → Fin m) (hf : StrictMono f) (y : Fin n) :
    countBad (univ.map (rowEmbed f hf y)) = countIndex f := by
  let e := rowEmbed f hf y
  let P : Finset (Grid m n) → Prop := fun S =>
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, badTriple m n p q r
  have hh : (Bad m n).filter (· ⊆ univ.map e) = ((univ.map e).powersetCard 3).filter P := by
    ext S
    simp only [mem_filter,mem_Bad_iff,mem_powersetCard,P]
    constructor
    · rintro ⟨⟨hc,hp⟩,hs⟩
      exact ⟨⟨hs,hc⟩,hp⟩
    · rintro ⟨⟨hs,hc⟩,hp⟩
      exact ⟨⟨hc,hp⟩,hs⟩
  unfold countBad countIndex
  change ((Bad m n).filter (· ⊆ univ.map e)).card = _
  rw [hh,count_erase_choices]
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,P,e]
  exact row_index f hf y i

theorem countBad_horizontal {m n : ℕ} (Q : Finset (Grid m n)) (hQ : Q.card = 4)
    (y : Fin n) (hy : ∀ p ∈ Q, p.2 = y) :
    ∃ f : Fin 4 → Fin m, ∃ hf : StrictMono f,
      Q = univ.map (rowEmbed f hf y) ∧ countBad Q = countIndex f := by
  obtain ⟨f,hf,he⟩ := horizontal_order Q hQ y hy
  refine ⟨f,hf,?_,?_⟩
  · rw [he,map_eq_image]
    rfl
  · have hh : Q = univ.map (rowEmbed f hf y) := by
      rw [he,map_eq_image]
      rfl
    rw [hh,row_count]

def swapGrid (m n : ℕ) : Grid m n ≃ Grid n m := Equiv.prodComm _ _

theorem swap_bad {m n : ℕ} (s : Finset (Grid m n)) :
    s ∈ Bad m n ↔ s.map (swapGrid m n).toEmbedding ∈ Bad n m := by
  let e := swapGrid m n
  have he (p q r : Grid m n) : badTriple m n p q r ↔ badTriple n m (e p) (e q) (e r) := by
    simp [badTriple,horizontal,vertical,e,swapGrid,or_comm]
  simp only [mem_Bad_iff,card_map]
  constructor
  · rintro ⟨hc,p,hp,q,hq,r,hr,h⟩
    exact ⟨hc,e p,mem_map_of_mem _ hp,e q,mem_map_of_mem _ hq,e r,mem_map_of_mem _ hr,(he p q r).mp h⟩
  · rintro ⟨hc,p,hp,q,hq,r,hr,h⟩
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hq
    obtain ⟨c,hc',rfl⟩ := mem_map.mp hr
    exact ⟨hc,a,ha,b,hb,c,hc',(he a b c).mpr h⟩

theorem swap_count {m n : ℕ} (Q : Finset (Grid m n)) :
    countBad (Q.map (swapGrid m n).toEmbedding) = countBad Q := by
  let e := swapGrid m n
  have eq : (Bad n m).filter (· ⊆ Q.map e.toEmbedding) =
      ((Bad m n).filter (· ⊆ Q)).map (e.finsetCongr.toEmbedding) := by
    ext S
    simp only [mem_filter,mem_map,Equiv.toEmbedding_apply,Equiv.finsetCongr_apply]
    constructor
    · rintro ⟨hB,hsub⟩
      let T := S.map e.symm.toEmbedding
      have hT : T.map e.toEmbedding = S := by
        simp [T,map_map]
      refine ⟨T,⟨?_,?_⟩,hT⟩
      · exact (swap_bad T).mpr (hT ▸ hB)
      · have hs : T.map e.toEmbedding ⊆ Q.map e.toEmbedding := hT ▸ hsub
        exact map_subset_map.mp hs
    · rintro ⟨T,⟨hB,hsub⟩,rfl⟩
      exact ⟨(swap_bad T).mp hB,map_subset_map.mpr hsub⟩
  unfold countBad
  change ((Bad n m).filter (· ⊆ Q.map e.toEmbedding)).card = _
  rw [eq,card_map]

theorem countBad_cap {m n : ℕ} (Q : Finset (Grid m n)) (hQ : Q.card = 4) :
    countBad Q ≤ 2 := by
  by_cases h : 1 < countBad Q
  · rcases countBad_gt_one_line Q hQ h with ⟨y,hy⟩|⟨x,hx⟩
    · obtain ⟨f,hf,_,hc⟩ := countBad_horizontal Q hQ y hy
      rw [hc]
      exact countIndex_le f hf
    · let e := swapGrid m n
      let S := Q.map e.toEmbedding
      have hs : S.card = 4 := by simp [S,hQ]
      have hy : ∀ p ∈ S, p.2 = x := by
        intro p hp
        obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
        exact hx q hq
      obtain ⟨f,hf,_,hc⟩ := countBad_horizontal S hs x hy
      have he : countBad S = countBad Q := swap_count Q
      rw [← he,hc]
      exact countIndex_le f hf
  · omega

#print axioms countBad_cap

end
end GridGeometry
end

-- Module DoubleLink
section
open Finset GridTriples GridDoubles
namespace GridGeometry
noncomputable section
open scoped Classical

theorem rowSet_eq_map {m n : ℕ} (y : Fin n) (c : Fin 3) (t s : ℕ)
    (h : s+span c*t<m) (f : Fin 4 → Fin m) (hf : StrictMono f)
    (h0 : (f 0).val = s) (h1 : (f 1).val = s+off1 c*t)
    (h2 : (f 2).val = s+off2 c*t) (h3 : (f 3).val = s+span c*t) :
    GridDoubles.rowSet y c t s h = univ.map (rowEmbed f hf y) := by
  have eq0 : (⟨s, by omega⟩ : Fin m) = f 0 := Fin.ext h0.symm
  have eq1 : (⟨s+off1 c*t, by rw [← h1]; exact (f 1).isLt⟩ : Fin m) = f 1 := Fin.ext h1.symm
  have eq2 : (⟨s+off2 c*t, by rw [← h2]; exact (f 2).isLt⟩ : Fin m) = f 2 := Fin.ext h2.symm
  have eq3 : (⟨s+span c*t, h⟩ : Fin m) = f 3 := Fin.ext h3.symm
  unfold GridDoubles.rowSet
  rw [eq0,eq1,eq2,eq3]
  ext p
  simp only [mem_map,mem_univ,true_and,rowEmbed,Function.Embedding.coeFn_mk,mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem rowDouble_correct {m n : ℕ} (Q : Finset (Grid m n)) :
    Q ∈ RowDoubles m n ↔ Q.card = 4 ∧ Horizontal Q ∧ countBad Q = 2 := by
  constructor
  · rintro h
    obtain ⟨y,c,t,s,ht,hs,rfl⟩ := mem_RowDoubles_iff.mp h
    have ho1 : off1 c ≤ span c := by fin_cases c <;> decide
    have ho2 : off2 c ≤ span c := by fin_cases c <;> decide
    have hl1 := Nat.mul_le_mul_right t ho1
    have hl2 := Nat.mul_le_mul_right t ho2
    let f : Fin 4 → Fin m := fun i =>
      if i=0 then ⟨s,by omega⟩ else
      if i=1 then ⟨s+off1 c*t,by omega⟩ else
      if i=2 then ⟨s+off2 c*t,by omega⟩ else
        ⟨s+span c*t,hs⟩
    have h0 : (f 0).val = s := by simp [f]
    have h1 : (f 1).val = s+off1 c*t := by simp [f]
    have h2 : (f 2).val = s+off2 c*t := by simp [f]
    have h3 : (f 3).val = s+span c*t := by simp [f]
    have hf : StrictMono f := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> change (f _).val < (f _).val <;>
        simp [h0,h1,h2,h3] <;> fin_cases c <;> simp [span,off1,off2] <;> omega
    rw [rowSet_eq_map y c t s hs f hf h0 h1 h2 h3]
    refine ⟨by simp,⟨y,?_⟩,?_⟩
    · intro p hp
      obtain ⟨i,_,rfl⟩ := mem_map.mp hp
      rfl
    · rw [row_count]
      apply (countIndex_two f hf).mpr
      use t,ht
      fin_cases c <;> simp [span,off1,off2,h0,h1,h2,h3]
  · rintro ⟨hc,⟨y,hy⟩,hb⟩
    obtain ⟨f,hf,hQ,hcnt⟩ := countBad_horizontal Q hc y hy
    have hi : countIndex f = 2 := hcnt.symm.trans hb
    obtain ⟨t,ht,h|h|h⟩ := (countIndex_two f hf).mp hi
    · apply mem_RowDoubles_iff.mpr
      refine ⟨y,0,t,(f 0).val,ht,by simp [span]; rw [← h.2.2]; exact (f 3).isLt,?_⟩
      rw [hQ]
      apply rowSet_eq_map y 0 t (f 0).val _ f hf rfl
      all_goals simp [span,off1,off2,h.1,h.2.1,h.2.2]
    · apply mem_RowDoubles_iff.mpr
      refine ⟨y,1,t,(f 0).val,ht,by simp [span]; rw [← h.2.2]; exact (f 3).isLt,?_⟩
      rw [hQ]
      apply rowSet_eq_map y 1 t (f 0).val _ f hf rfl
      all_goals simp [span,off1,off2,h.1,h.2.1,h.2.2]
    · apply mem_RowDoubles_iff.mpr
      refine ⟨y,2,t,(f 0).val,ht,by simp [span]; rw [← h.2.2]; exact (f 3).isLt,?_⟩
      rw [hQ]
      apply rowSet_eq_map y 2 t (f 0).val _ f hf rfl
      all_goals simp [span,off1,off2,h.1,h.2.1,h.2.2]

end
end GridGeometry
end

-- Module SumArithmetic
section
open Finset
namespace GridGeometry

theorem sum_twice (n d : ℕ) (q : ℕ) (hq : d*q ≤ n) :
    2 * ((∑ t ∈ Icc 1 q, (n-d*t) : ℕ) : ℤ) =
      2*(q:ℤ)*n - d*(q:ℤ)*(q+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq' : d*q ≤ n := (Nat.mul_le_mul_left d (Nat.le_succ q)).trans hq
    have h := ih hq'
    rw [sum_Icc_succ_top (by omega),Nat.cast_add,Nat.cast_sub hq]
    push_cast at h ⊢
    ring_nf at h ⊢
    linarith only [h]

theorem twice_T (n d : ℕ) : 2*(GridTriples.T n d : ℤ) = GridCount.twiceSum n d := by
  unfold GridTriples.T GridCount.twiceSum
  apply sum_twice
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self n d

theorem cast_choose4 (n : ℕ) (hn : 3 ≤ n) :
    24*(n.choose 4 : ℤ) = (n:ℤ)*((n:ℤ)-1)*((n:ℤ)-2)*((n:ℤ)-3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 4
  norm_num [Nat.descFactorial] at h
  have h' := congrArg (fun x : ℕ => (x:ℤ)) h
  push_cast [Nat.cast_sub (show 1≤n by omega), Nat.cast_sub (show 2≤n by omega),
    Nat.cast_sub (show 3≤n by omega)] at h'
  nlinarith only [h']

#print axioms twice_T
#print axioms cast_choose4
end GridGeometry
end

-- Module Count4
section
open Finset GridTriples GridDoubles GridGeometry

namespace GridResult
noncomputable section
open scoped Classical

def All4 (m n : ℕ) : Finset (Finset (Grid m n)) := (univ : Finset (Grid m n)).powersetCard 4

def Doubles (m n : ℕ) : Finset (Finset (Grid m n)) :=
  (All4 m n).filter (fun Q => countBad Q = 2)

def ColDoubles (m n : ℕ) : Finset (Finset (Grid m n)) :=
  (RowDoubles n m).map ((swapGrid n m).finsetCongr.toEmbedding)

theorem mem_ColDoubles_iff {m n : ℕ} (Q : Finset (Grid m n)) :
    Q ∈ ColDoubles m n ↔ Q.card = 4 ∧ Vertical Q ∧ countBad Q = 2 := by
  let e := swapGrid n m
  simp only [ColDoubles,mem_map,Equiv.toEmbedding_apply,Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨S,hS,rfl⟩
    obtain ⟨hc,⟨y,hy⟩,hb⟩ := (rowDouble_correct S).mp hS
    refine ⟨by simp [hc],⟨y,?_⟩,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      exact hy q hq
    · rw [swap_count,hb]
  · rintro ⟨hc,⟨x,hx⟩,hb⟩
    let S := Q.map e.symm.toEmbedding
    have hswap : S.map e.toEmbedding = Q := by simp [S,map_map]
    refine ⟨S,?_,hswap⟩
    apply (rowDouble_correct S).mpr
    refine ⟨by simp [S,hc],⟨x,?_⟩,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      exact hx q hq
    · have he := swap_count S
      change countBad (S.map e.toEmbedding) = countBad S at he
      rw [hswap,hb] at he
      exact he.symm

theorem doubles_eq (m n : ℕ) : Doubles m n = RowDoubles m n ∪ ColDoubles m n := by
  ext Q
  simp only [Doubles, All4,mem_filter,mem_powersetCard,subset_univ,true_and,mem_union,
    rowDouble_correct,mem_ColDoubles_iff]
  constructor
  · rintro ⟨hc,hb⟩
    rcases countBad_gt_one_line Q hc (by omega) with hh|hv
    · exact Or.inl ⟨hc,hh,hb⟩
    · exact Or.inr ⟨hc,hv,hb⟩
  · rintro (⟨hc,_,hb⟩|⟨hc,_,hb⟩) <;> exact ⟨hc,hb⟩

theorem doubles_disjoint (m n : ℕ) : Disjoint (RowDoubles m n) (ColDoubles m n) := by
  apply disjoint_left.mpr
  intro Q hR hC
  obtain ⟨hc,hh,_⟩ := (rowDouble_correct Q).mp hR
  obtain ⟨_,hv,_⟩ := (mem_ColDoubles_iff Q).mp hC
  have h := mixed_small hh hv
  rw [inter_self,hc] at h
  omega

theorem card_doubles (m n : ℕ) : (Doubles m n).card =
    n*(T m 3+2*T m 4) + m*(T n 3+2*T n 4) := by
  rw [doubles_eq,card_union_of_disjoint (doubles_disjoint m n),card_RowDoubles]
  simp [ColDoubles,card_RowDoubles]

-- Exact original combinatorial definition, generalized to rectangles.
def good (m n : ℕ) (S : Finset (Grid m n)) : Prop :=
  S.card = 4 ∧ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ¬ badTriple m n p q r

def a (m n : ℕ) : ℕ := ((univ : Finset (Grid m n)).powerset.filter (good m n)).card

theorem good_iff {m n : ℕ} (Q : Finset (Grid m n)) :
    good m n Q ↔ Q.card = 4 ∧ countBad Q = 0 := by
  unfold good countBad
  rw [card_eq_zero]
  constructor
  · rintro ⟨hc,hgood⟩
    refine ⟨hc,?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro T hT
    obtain ⟨hB,hsub⟩ := mem_filter.mp hT
    obtain ⟨_,p,hp,q,hq,r,hr,hbad⟩ := mem_Bad_iff.mp hB
    exact hgood p (hsub hp) q (hsub hq) r (hsub hr) hbad
  · rintro ⟨hc,hB⟩
    refine ⟨hc,?_⟩
    intro p hp q hq r hr hbad
    have hpq : p ≠ q := hbad.elim And.left And.left
    have hpr : p ≠ r := hbad.elim (fun h => h.2.1) (fun h => h.2.1)
    have hqr : q ≠ r := hbad.elim (fun h => h.2.2.1) (fun h => h.2.2.1)
    let T : Finset (Grid m n) := {p,q,r}
    have ht : T.card = 3 := by simp [T,hpq,hpr,hqr,card_insert_of_notMem]
    have hm : T ∈ (Bad m n).filter (· ⊆ Q) := by
      apply mem_filter.mpr
      refine ⟨mem_Bad_iff.mpr ⟨ht,p,by simp [T],q,by simp [T],r,by simp [T],hbad⟩,?_⟩
      simp [T,insert_subset,hp,hq,hr]
    rw [hB] at hm
    exact notMem_empty T hm

theorem rectangle_count (m n : ℕ) :
    a m n + (n*T m 2 + m*T n 2)*(m*n-3) =
    (m*n).choose 4 + n*(T m 3+2*T m 4) + m*(T n 3+2*T n 4) := by
  have h := GridIncidence.count_good (Bad m n)
    (fun S hS => (mem_Bad_iff.mp hS).1)
    (fun Q hQ => countBad_cap Q (mem_powersetCard.mp hQ).2)
  have ha : a m n = (((univ : Finset (Grid m n)).powersetCard 4).filter
    (fun Q => ((Bad m n).filter (· ⊆ Q)).card = 0)).card := by
    unfold a
    congr 1
    ext Q
    simp only [mem_filter,mem_powerset,mem_powersetCard,subset_univ,true_and,good_iff,countBad]
  rw [← ha,card_bad,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  change a m n + (n*T m 2 + m*T n 2)*(m*n-3) = (m*n).choose 4 + (Doubles m n).card at h
  rw [card_doubles] at h
  omega

#print axioms rectangle_count

theorem square_scaled (n : ℕ) (hn : 1 ≤ n) : 24*(a n n : ℤ) = GridCount.scaled n := by
  by_cases hsmall : n = 1
  · subst n
    have h := rectangle_count 1 1
    norm_num [T] at h
    norm_num [h,GridCount.scaled,Nat.choose]
  · have hl : 2 ≤ n := by omega
    have hn3 : 3 ≤ n*n := by nlinarith
    have h := congrArg (fun x : ℕ => (x:ℤ)) (rectangle_count n n)
    push_cast [Nat.cast_sub hn3] at h
    have h2 := twice_T n 2
    have h3 := twice_T n 3
    have h4 := twice_T n 4
    have hc := cast_choose4 (n*n) hn3
    push_cast at hc
    rw [← GridCount.counted_scaled]
    unfold GridCount.countedScaled
    linear_combination 24*h + hc - 24*(n:ℤ)*((n:ℤ)^2-3)*h2 +
      24*(n:ℤ)*h3 + 48*(n:ℤ)*h4

#print axioms square_scaled

-- Exact signed recurrence, in forward-shift notation. This is the original
-- conjecture for n>21 with m=n-21; the Nat subtractions in upstream were wrong.
theorem correct_recurrence (m : ℕ) (hm : 1 ≤ m) :
    GridCount.recurrence (fun n => (a n n : ℤ)) m = 0 := by
  have hr := GridCount.scaled_recurrence m
  have e (k : ℕ) : GridCount.scaled (m+k) = 24*(a (m+k) (m+k):ℤ) :=
    (square_scaled _ (by omega)).symm
  have em := (square_scaled m hm).symm
  unfold GridCount.recurrence at *
  simp_rw [e,em] at hr
  dsimp
  linarith

#print axioms correct_recurrence
end
end GridResult
end

-- Module SignedMain
section
namespace GridResult

private theorem shift_eq (n k : ℕ) (hn:21<n) (hk:k≤21) : n-21+(21-k)=n-k := by omega

theorem recurrence_backward (f : ℕ → ℤ) (n : ℕ) (hn : 21<n)
    (hr : GridCount.recurrence f (n-21) = 0) :
    f n = 3*f (n-1) - f (n-2) - 3*f (n-3) + f (n-4) - 3*f (n-5) + 8*f (n-6) - 2*f (n-8) - 2*f (n-9) - 10*f (n-10) + 10*f (n-11) + 2*f (n-12) + 2*f (n-13) - 8*f (n-15) + 3*f (n-16) - f (n-17) + 3*f (n-18) + f (n-19) - 3*f (n-20) + f (n-21) := by
  unfold GridCount.recurrence at hr
  have h0 : n-21+21 = n := by simpa using shift_eq n 0 hn (by decide)
  have h1 : n-21+20 = n-1 := by simpa only [Nat.reduceSub] using shift_eq n 1 hn (by decide)
  have h2 : n-21+19 = n-2 := by simpa only [Nat.reduceSub] using shift_eq n 2 hn (by decide)
  have h3 : n-21+18 = n-3 := by simpa only [Nat.reduceSub] using shift_eq n 3 hn (by decide)
  have h4 : n-21+17 = n-4 := by simpa only [Nat.reduceSub] using shift_eq n 4 hn (by decide)
  have h5 : n-21+16 = n-5 := by simpa only [Nat.reduceSub] using shift_eq n 5 hn (by decide)
  have h6 : n-21+15 = n-6 := by simpa only [Nat.reduceSub] using shift_eq n 6 hn (by decide)
  have h8 : n-21+13 = n-8 := by simpa only [Nat.reduceSub] using shift_eq n 8 hn (by decide)
  have h9 : n-21+12 = n-9 := by simpa only [Nat.reduceSub] using shift_eq n 9 hn (by decide)
  have h10 : n-21+11 = n-10 := by simpa only [Nat.reduceSub] using shift_eq n 10 hn (by decide)
  have h11 : n-21+10 = n-11 := by simpa only [Nat.reduceSub] using shift_eq n 11 hn (by decide)
  have h12 : n-21+9 = n-12 := by simpa only [Nat.reduceSub] using shift_eq n 12 hn (by decide)
  have h13 : n-21+8 = n-13 := by simpa only [Nat.reduceSub] using shift_eq n 13 hn (by decide)
  have h15 : n-21+6 = n-15 := by simpa only [Nat.reduceSub] using shift_eq n 15 hn (by decide)
  have h16 : n-21+5 = n-16 := by simpa only [Nat.reduceSub] using shift_eq n 16 hn (by decide)
  have h17 : n-21+4 = n-17 := by simpa only [Nat.reduceSub] using shift_eq n 17 hn (by decide)
  have h18 : n-21+3 = n-18 := by simpa only [Nat.reduceSub] using shift_eq n 18 hn (by decide)
  have h19 : n-21+2 = n-19 := by simpa only [Nat.reduceSub] using shift_eq n 19 hn (by decide)
  have h20 : n-21+1 = n-20 := by simpa only [Nat.reduceSub] using shift_eq n 20 hn (by decide)
  simp only [h0,h1,h2,h3,h4,h5,h6,h8,h9,h10,h11,h12,h13,h15,h16,h17,h18,h19,h20] at hr
  linarith only [hr]

theorem signed_main (n : ℕ) (hn : 21<n) :
    (a n n : ℤ) =
      3*(a (n-1) (n-1) : ℤ) - (a (n-2) (n-2) : ℤ) - 3*(a (n-3) (n-3) : ℤ) + (a (n-4) (n-4) : ℤ) - 3*(a (n-5) (n-5) : ℤ) + 8*(a (n-6) (n-6) : ℤ) - 2*(a (n-8) (n-8) : ℤ) - 2*(a (n-9) (n-9) : ℤ) - 10*(a (n-10) (n-10) : ℤ) + 10*(a (n-11) (n-11) : ℤ) + 2*(a (n-12) (n-12) : ℤ) + 2*(a (n-13) (n-13) : ℤ) - 8*(a (n-15) (n-15) : ℤ) + 3*(a (n-16) (n-16) : ℤ) - (a (n-17) (n-17) : ℤ) + 3*(a (n-18) (n-18) : ℤ) + (a (n-19) (n-19) : ℤ) - 3*(a (n-20) (n-20) : ℤ) + (a (n-21) (n-21) : ℤ) :=
  recurrence_backward (fun n => (a n n : ℤ)) n hn
    (correct_recurrence (n-21) (by omega))

#print axioms signed_main
end GridResult
end

-- Module GeneratingFunction
section

open PowerSeries Finset GridResult
namespace GridGF
open scoped PowerSeries
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

noncomputable def A : PowerSeries ℤ := PowerSeries.mk (fun n => (a n n : ℤ))
noncomputable def D : PowerSeries ℤ :=
  (1-X)^9*(1+X)^4*(1+X^2)^2*(1+X+X^2)^2

noncomputable def N : PowerSeries ℤ :=
  C (1:ℤ) * X^2 + C (87:ℤ) * X^3 + C (1351:ℤ) * X^4 + C (7043:ℤ) * X^5 + C (23072:ℤ) * X^6 + C (52978:ℤ) * X^7 + C (95887:ℤ) * X^8 + C (138345:ℤ) * X^9 + C (166488:ℤ) * X^10 + C (164998:ℤ) * X^11 + C (137795:ℤ) * X^12 + C (94181:ℤ) * X^13 + C (52940:ℤ) * X^14 + C (23010:ℤ) * X^15 + C (7601:ℤ) * X^16 + C (1647:ℤ) * X^17 + C (251:ℤ) * X^18 + C (15:ℤ) * X^19 + C (-10:ℤ) * X^20

theorem a_zero : a 0 0 = 0 := by
  have h := rectangle_count 0 0
  norm_num [GridTriples.T,Nat.choose] at h
  exact h

theorem a_formula (n : ℕ) : (a n n : ℤ) = GridCount.scaled n / 24 := by
  by_cases h : n = 0
  · subst n
    norm_num [a_zero,GridCount.scaled]
  · have hq := square_scaled n (by omega)
    omega

attribute [local irreducible] GridResult.a

private theorem a_0 : (a 0 0 : ℤ) = 0 := by
  rw [a_formula]
  decide +kernel

private theorem a_1 : (a 1 1 : ℤ) = 0 := by
  rw [a_formula]
  decide +kernel

private theorem a_2 : (a 2 2 : ℤ) = 1 := by
  rw [a_formula]
  decide +kernel

private theorem a_3 : (a 3 3 : ℤ) = 90 := by
  rw [a_formula]
  decide +kernel

private theorem a_4 : (a 4 4 : ℤ) = 1620 := by
  rw [a_formula]
  decide +kernel

private theorem a_5 : (a 5 5 : ℤ) = 11810 := by
  rw [a_formula]
  decide +kernel

private theorem a_6 : (a 6 6 : ℤ) = 56613 := by
  rw [a_formula]
  decide +kernel

private theorem a_7 : (a 7 7 : ℤ) = 206234 := by
  rw [a_formula]
  decide +kernel

private theorem a_8 : (a 8 8 : ℤ) = 623904 := by
  rw [a_formula]
  decide +kernel

private theorem a_9 : (a 9 9 : ℤ) = 1641654 := by
  rw [a_formula]
  decide +kernel

private theorem a_10 : (a 10 10 : ℤ) = 3882985 := by
  rw [a_formula]
  decide +kernel

private theorem a_11 : (a 11 11 : ℤ) = 8431280 := by
  rw [a_formula]
  decide +kernel

private theorem a_12 : (a 12 12 : ℤ) = 17078364 := by
  rw [a_formula]
  decide +kernel

private theorem a_13 : (a 13 13 : ℤ) = 32641102 := by
  rw [a_formula]
  decide +kernel

private theorem a_14 : (a 14 14 : ℤ) = 59401153 := by
  rw [a_formula]
  decide +kernel

private theorem a_15 : (a 15 15 : ℤ) = 103638420 := by
  rw [a_formula]
  decide +kernel

private theorem a_16 : (a 16 16 : ℤ) = 174341920 := by
  rw [a_formula]
  decide +kernel

private theorem a_17 : (a 17 17 : ℤ) = 284041304 := by
  rw [a_formula]
  decide +kernel

private theorem a_18 : (a 18 18 : ℤ) = 449881893 := by
  rw [a_formula]
  decide +kernel

private theorem a_19 : (a 19 19 : ℤ) = 694849380 := by
  rw [a_formula]
  decide +kernel

private theorem a_20 : (a 20 20 : ℤ) = 1049316180 := by
  rw [a_formula]
  decide +kernel

private theorem a_21 : (a 21 21 : ℤ) = 1552766796 := by
  rw [a_formula]
  decide +kernel


theorem expanded (F : PowerSeries ℤ) : D*F =
  C (1:ℤ) * (X^0*F) + C (-3:ℤ) * (X^1*F) + C (1:ℤ) * (X^2*F) + C (3:ℤ) * (X^3*F) + C (-1:ℤ) * (X^4*F) + C (3:ℤ) * (X^5*F) + C (-8:ℤ) * (X^6*F) + C (2:ℤ) * (X^8*F) + C (2:ℤ) * (X^9*F) + C (10:ℤ) * (X^10*F) + C (-10:ℤ) * (X^11*F) + C (-2:ℤ) * (X^12*F) + C (-2:ℤ) * (X^13*F) + C (8:ℤ) * (X^15*F) + C (-3:ℤ) * (X^16*F) + C (1:ℤ) * (X^17*F) + C (-3:ℤ) * (X^18*F) + C (-1:ℤ) * (X^19*F) + C (3:ℤ) * (X^20*F) + C (-1:ℤ) * (X^21*F) := by
  simp [D]
  ring

theorem coeff_A (n : ℕ) : coeff n A = (a n n : ℤ) := by
  simp [A]

def conv (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  (1:ℤ) * (if 0 ≤ n then f (n-0) else 0) + (-3:ℤ) * (if 1 ≤ n then f (n-1) else 0) + (1:ℤ) * (if 2 ≤ n then f (n-2) else 0) + (3:ℤ) * (if 3 ≤ n then f (n-3) else 0) + (-1:ℤ) * (if 4 ≤ n then f (n-4) else 0) + (3:ℤ) * (if 5 ≤ n then f (n-5) else 0) + (-8:ℤ) * (if 6 ≤ n then f (n-6) else 0) + (2:ℤ) * (if 8 ≤ n then f (n-8) else 0) + (2:ℤ) * (if 9 ≤ n then f (n-9) else 0) + (10:ℤ) * (if 10 ≤ n then f (n-10) else 0) + (-10:ℤ) * (if 11 ≤ n then f (n-11) else 0) + (-2:ℤ) * (if 12 ≤ n then f (n-12) else 0) + (-2:ℤ) * (if 13 ≤ n then f (n-13) else 0) + (8:ℤ) * (if 15 ≤ n then f (n-15) else 0) + (-3:ℤ) * (if 16 ≤ n then f (n-16) else 0) + (1:ℤ) * (if 17 ≤ n then f (n-17) else 0) + (-3:ℤ) * (if 18 ≤ n then f (n-18) else 0) + (-1:ℤ) * (if 19 ≤ n then f (n-19) else 0) + (3:ℤ) * (if 20 ≤ n then f (n-20) else 0) + (-1:ℤ) * (if 21 ≤ n then f (n-21) else 0)

theorem conv_large (f : ℕ → ℤ) (n : ℕ) (hn : 21 < n)
    (hr : GridCount.recurrence f (n-21) = 0) : conv f n = 0 := by
  have eq := recurrence_backward f n hn hr
  unfold conv
  simp only [if_pos (Nat.le_trans (by decide : 0 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 1 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 2 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 3 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 4 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 5 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 6 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 8 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 9 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 10 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 11 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 12 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 13 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 15 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 16 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 17 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 18 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 19 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 20 ≤ 21) (Nat.le_of_lt hn)), if_pos (Nat.le_trans (by decide : 21 ≤ 21) (Nat.le_of_lt hn)),Nat.sub_zero]
  linear_combination eq

theorem coeff_expanded (n : ℕ) :
    coeff n (D*A) =
    conv (fun n => (a n n : ℤ)) n := by
  rw [expanded]
  simp only [map_add,coeff_C_mul,coeff_X_pow_mul',coeff_A,conv]

theorem generating_function : D*A = N := by
  ext n
  rw [coeff_expanded]
  unfold N
  simp only [map_add,coeff_C_mul_X_pow]
  by_cases h : n ≤ 21
  · unfold conv
    interval_cases n <;>
      simp only [Nat.reduceSub, if_true, if_false,
        a_0, a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10, a_11, a_12, a_13, a_14, a_15, a_16, a_17, a_18, a_19, a_20, a_21] <;> norm_num
  · have hzero := conv_large (fun n => (a n n : ℤ)) n (by omega)
      (correct_recurrence (n-21) (by omega))
    rw [hzero]
    simp only [if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 2 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 3 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 4 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 5 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 6 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 7 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 8 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 9 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 10 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 11 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 12 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 13 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 14 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 15 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 16 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 17 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 18 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 19 ≤ 21) (Nat.lt_of_not_ge h))), if_neg (ne_of_gt (lt_of_le_of_lt (by decide : 20 ≤ 21) (Nat.lt_of_not_ge h)))]
    norm_num

#print axioms generating_function
end GridGF
end

