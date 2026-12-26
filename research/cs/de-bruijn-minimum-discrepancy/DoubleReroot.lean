import Reroot
import BuildAlternating

namespace DoubleReroot
open PathDouble LatinProlong Reroot Augment BuildAlternating CycleSplice

theorem swap_inv_same {A:Type} (a:A) : (swapRoot a).inv (some a)=none := by
  classical
  simp [swapRoot]

theorem swap_inv_diff {A:Type} (a b:A) (h:b≠a) : (swapRoot a).inv (some b)=some b := by
  classical
  simp [swapRoot,h]

def exchange {A:Type} [DecidableEq A] (a:A) : Sum A A→Sum A A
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

variable (O:BuildAlternating.CyclicOrder A) (L:A→A→A) (hL:Latin L)
    (t:A→A) (ht:Bij t) (hc:Bij (fun a=>L a (t a)))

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
#print axioms DoubleReroot.finish_formula
#print axioms DoubleReroot.old_finish
