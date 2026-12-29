import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic.FinCases

namespace ThreeSwitch

abbrev Cut6 := Fin 6 → Bool

def cnt (x : Cut6) : Nat := (Finset.univ.filter fun i => x i = true).card

def proper (x : Cut6) : Prop := (∃ i, x i = true) ∧ ∃ i, x i = false

def E0 (x : Cut6) : Prop := x 0 = x 1 ∧ x 2 = x 3 ∧ x 4 = x 5
def E1 (x : Cut6) : Prop := x 0 = x 2 ∧ x 1 = x 5 ∧ x 3 = x 4
def E2 (x : Cut6) : Prop := x 0 = x 4 ∧ x 1 = x 3 ∧ x 2 = x 5
instance (x : Cut6) : Decidable (proper x) := by unfold proper; infer_instance
instance (x : Cut6) : Decidable (E0 x) := by unfold E0; infer_instance
instance (x : Cut6) : Decidable (E1 x) := by unfold E1; infer_instance
instance (x : Cut6) : Decidable (E2 x) := by unfold E2; infer_instance

-- The three possible choices of f suffice after allowing either orientation of each cut.
def comb (x y : Cut6) (a b : Bool) : Cut6 := fun i => (x i == a) && (y i == b)

-- A closed cut of E1 and a closed cut of E2 force a nontrivial E0-closed
-- Boolean combination, when all their common parts have even cardinality.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_cut : ∀ x y : Cut6,
    proper x → proper y → E1 x → E2 y →
    (∀ a b : Bool, cnt (comb x y a b) % 2 = 0) →
    ∃ a b : Bool, proper (comb x y a b) ∧ E0 (comb x y a b) := by
  intro x y hx hy hx1 hy2 hab
  obtain ⟨h01,h15,h34⟩ := hx1
  obtain ⟨h04,h13,h25⟩ := hy2
  have ex : x = ![x 0,x 1,x 0,x 3,x 3,x 1] := by
    funext i; fin_cases i <;> first | rfl | exact h01.symm | exact h15.symm | exact h34.symm
  have ey : y = ![y 0,y 1,y 2,y 1,y 0,y 2] := by
    funext i; fin_cases i <;> first | rfl | exact h04.symm | exact h13.symm | exact h25.symm
  have small : ∀ a b c d e f : Bool,
    proper ![a,b,a,c,c,b] → proper ![d,e,f,e,d,f] →
    (∀ s t : Bool, cnt (comb ![a,b,a,c,c,b] ![d,e,f,e,d,f] s t) % 2 = 0) →
    ∃ s t : Bool, proper (comb ![a,b,a,c,c,b] ![d,e,f,e,d,f] s t) ∧
      E0 (comb ![a,b,a,c,c,b] ![d,e,f,e,d,f] s t) := by decide
  rw [ex] at hx
  rw [ey] at hy
  rw [ex,ey] at hab ⊢
  exact small _ _ _ _ _ _ hx hy hab

open SimpleGraph

def Closed {V : Type*} (H : SimpleGraph V) (x : V → Bool) : Prop :=
  ∀ u v, H.Adj u v → x u = x v

lemma closed_constant {V : Type*} {H : SimpleGraph V} {x : V → Bool}
    (hx : Closed H x) {u v : V} (h : H.Reachable u v) : x u = x v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons ha _ ih => exact (hx _ _ ha).trans ih

lemma exists_closed {V : Type*} {H : SimpleGraph V} (h : ¬ H.Preconnected) :
    ∃ x : V → Bool, Closed H x ∧ ∃ u v, x u ≠ x v := by
  classical
  unfold SimpleGraph.Preconnected at h
  push Not at h
  obtain ⟨u,v,huv⟩ := h
  let x : V → Bool := fun w => if H.Reachable u w then true else false
  refine ⟨x, ?_, u,v,?_⟩
  · intro s t hst
    have he : H.Reachable u s ↔ H.Reachable u t :=
      ⟨fun hs => hs.trans hst.reachable, fun ht => ht.trans hst.symm.reachable⟩
    simp [x,he]
  · simp [x,huv]

def P0 {V : Type*} (p : Fin 6 ↪ V) : SimpleGraph V :=
  edge (p 0) (p 1) ⊔ edge (p 2) (p 3) ⊔ edge (p 4) (p 5)
def P1 {V : Type*} (p : Fin 6 ↪ V) : SimpleGraph V :=
  edge (p 0) (p 2) ⊔ edge (p 1) (p 5) ⊔ edge (p 3) (p 4)
def P2 {V : Type*} (p : Fin 6 ↪ V) : SimpleGraph V :=
  edge (p 0) (p 4) ⊔ edge (p 1) (p 3) ⊔ edge (p 2) (p 5)

lemma closed_sup {V : Type*} (H K : SimpleGraph V) (x : V → Bool) :
    Closed (H ⊔ K) x ↔ Closed H x ∧ Closed K x := by
  unfold Closed; simp only [sup_adj]; constructor
  · intro h; exact ⟨fun u v e => h u v (Or.inl e), fun u v e => h u v (Or.inr e)⟩
  · rintro ⟨h,k⟩ u v (e|e); exact h u v e; exact k u v e

lemma closed_edge {V : Type*} (a b : V) (x : V → Bool) (hab : a ≠ b) :
    Closed (edge a b) x ↔ x a = x b := by
  constructor
  · intro h; apply h; exact (edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hab⟩
  · intro h u v e
    rcases ((edge_adj _ _ _ _).mp e).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact h.symm

lemma closed_P0 {V : Type*} (p : Fin 6 ↪ V) (x : V → Bool) :
    Closed (P0 p) x ↔ E0 (x ∘ p) := by
  simp [P0, E0, closed_sup, closed_edge, p.injective.ne, and_assoc]
lemma closed_P1 {V : Type*} (p : Fin 6 ↪ V) (x : V → Bool) :
    Closed (P1 p) x ↔ E1 (x ∘ p) := by
  simp [P1, E1, closed_sup, closed_edge, p.injective.ne, and_assoc]
lemma closed_P2 {V : Type*} (p : Fin 6 ↪ V) (x : V → Bool) :
    Closed (P2 p) x ↔ E2 (x ∘ p) := by
  simp [P2, E2, closed_sup, closed_edge, p.injective.ne, and_assoc]

lemma proper_ports {V : Type*} (H : SimpleGraph V) (p : Fin 6 ↪ V)
    (h0 : (H ⊔ P0 p).Preconnected) (x : V → Bool) (hx : Closed H x)
    (hn : ∃ u v, x u ≠ x v) : proper (x ∘ p) := by
  classical
  by_contra hp
  unfold proper at hp
  have hE : E0 (x ∘ p) := by
    by_cases ht : ∃ i : Fin 6, (x ∘ p) i = true
    · have hf : ¬ ∃ i : Fin 6, (x ∘ p) i = false := fun hf => hp ⟨ht,hf⟩
      have hh : ∀ i : Fin 6, x (p i) = true := fun i => by
        cases h : x (p i) with
        | false => exact (hf ⟨i,h⟩).elim
        | true => rfl
      simp [E0,hh]
    · have hh : ∀ i : Fin 6, x (p i) = false := fun i => by
        cases h : x (p i) with
        | false => rfl
        | true => exact (ht ⟨i,h⟩).elim
      simp [E0,hh]
  obtain ⟨u,v,huv⟩ := hn
  exact huv (closed_constant ((closed_sup _ _ _).mpr ⟨hx,(closed_P0 _ _).mpr hE⟩) (h0 u v))

lemma closed_count_even {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (p : Fin 6 ↪ V)
    (hodd : ∀ v : V, Odd (H.degree v) ↔ ∃ i, p i = v)
    (x : V → Bool) (hx : Closed H x) : cnt (x ∘ p) % 2 = 0 := by
  classical
  let S : Set V := {v | x v = true}
  have hd (v : S) : (H.induce S).degree v = H.degree v.val := by
    apply degree_induce_of_neighborSet_subset
    intro w hw
    exact (hx v.val w hw).symm.trans v.property
  have he := (H.induce S).even_card_odd_degree_vertices
  have hc : cnt (x ∘ p) = (Finset.univ.filter fun v : S => Odd ((H.induce S).degree v)).card := by
    unfold cnt
    apply Finset.card_bij (fun i hi => (⟨p i, (Finset.mem_filter.mp hi).2⟩ : S))
    · intro i hi
      rw [Finset.mem_filter, hd]
      exact ⟨Finset.mem_univ _, (hodd _).mpr ⟨i,rfl⟩⟩
    · intro i hi j hj h
      exact p.injective (congrArg Subtype.val h)
    · intro v hv
      rw [Finset.mem_filter, hd] at hv
      obtain ⟨i,hi⟩ := (hodd _).mp hv.2
      have hi' : i ∈ Finset.univ.filter (fun i : Fin 6 => (x ∘ p) i = true) := by
        simp [Function.comp_apply,hi]
        exact v.property
      exact ⟨i,hi',Subtype.ext hi⟩
  rw [hc]
  exact Nat.even_iff.mp he

theorem three_switch {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (p : Fin 6 ↪ V) (hodd : ∀ v : V, Odd (H.degree v) ↔ ∃ i, p i = v)
    (h0 : (H ⊔ P0 p).Preconnected) :
    (H ⊔ P1 p).Preconnected ∨ (H ⊔ P2 p).Preconnected := by
  classical
  by_contra h
  push Not at h
  obtain ⟨x,hx,hnx⟩ := exists_closed h.1
  obtain ⟨y,hy,hny⟩ := exists_closed h.2
  obtain ⟨hxH,hx1⟩ := (closed_sup _ _ _).mp hx
  obtain ⟨hyH,hy2⟩ := (closed_sup _ _ _).mp hy
  have hz (a b : Bool) : Closed H (fun v => (x v == a) && (y v == b)) := by
    intro u v e; simp only [hxH _ _ e,hyH _ _ e]
  obtain ⟨a,b,hab,hE⟩ := finite_cut (x ∘ p) (y ∘ p)
    (proper_ports H p h0 x hxH hnx) (proper_ports H p h0 y hyH hny)
    ((closed_P1 p x).mp hx1) ((closed_P2 p y).mp hy2)
    (fun a b => closed_count_even H p hodd _ (hz a b))
  let z : V → Bool := fun v => (x v == a) && (y v == b)
  have hcl : Closed (H ⊔ P0 p) z := (closed_sup _ _ _).mpr ⟨hz a b,(closed_P0 p z).mpr hE⟩
  obtain ⟨⟨i,hi⟩,j,hj⟩ := hab
  have he := closed_constant hcl (h0 (p i) (p j))
  change z (p i) = true at hi
  change z (p j) = false at hj
  rw [hi,hj] at he
  contradiction

#print axioms three_switch
end ThreeSwitch
