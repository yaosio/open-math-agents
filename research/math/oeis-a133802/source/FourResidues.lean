import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

namespace FourResidues
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def forbidden (a n : G) : Finset G := {0,-a,n,n+a}

theorem forbidden_card (a n : G) (ha : a≠0) (h2a : a+a≠0) :
    (forbidden a n).card =
      if n = -a then 2 else if n=0 ∨ n=-(a+a) then 3 else 4 := by
  have hn : -a ≠ 0 := neg_ne_zero.mpr ha
  have hna : -a≠a := by
    intro h
    apply h2a
    calc a+a = a+(-a) := by nth_rw 2 [←h]
         _=0 := add_neg_cancel a
  by_cases h : n = -a
  · subst n
    simp [forbidden,ha,hn]
  by_cases h0 : n=0
  · subst n
    simp [forbidden,ha,hn,hna,Ne.symm hna,Ne.symm ha]
  by_cases h8 : n=-(a+a)
  · subst n
    have hN : -(a+a)≠0 := neg_ne_zero.mpr h2a
    have hNa : -(a+a)≠ -a := by
      intro he
      apply ha
      have H := congrArg Neg.neg he
      simpa using add_left_cancel (show a+a=a+0 by simpa using H)
    have hadd : -(a+a)+a= -a := by abel
    have hN' : -a + -a ≠ 0 := by simpa using hN
    have hNa' : -a + -a ≠ -a := by simpa using hNa
    simp [forbidden,hN,hn,hNa,Ne.symm hNa,hadd,h,hN',hNa',Ne.symm hN',Ne.symm hNa',Ne.symm hn]
  · have hsum0 : n+a≠0 := by
      intro he
      apply h
      calc n=n+a+(-a) := by abel
        _= -a := by rw [he,zero_add]
    have hsumneg : n+a≠ -a := by
      intro he
      apply h8
      calc n=n+a+(-a) := by abel
        _= -(a+a) := by rw [he]; abel
    have hsumN : n+a≠n := by
      intro he
      apply ha
      exact add_left_cancel (show n+a=n+0 by simpa using he)
    have h8' : n≠ -a + -a := by simpa using h8
    simp [forbidden,h,h0,h8,h8',hn,ha,hsum0,hsumneg,hsumN,Ne.symm h,Ne.symm h0,
      Ne.symm hn,Ne.symm hsum0,Ne.symm hsumneg,Ne.symm hsumN]

end FourResidues
#print axioms FourResidues.forbidden_card
