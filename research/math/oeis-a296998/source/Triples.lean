import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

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
