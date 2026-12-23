-- Historical PrimitiveOddLayer proof, using the existing direct LTE lemma instead of its former wrapper.
import TernaryNeutralSupply
import Mathlib.FieldTheory.Finite.Basic

namespace PrimitiveLayerSupply
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid

theorem linear_le_pow {x : ℕ} (hx : 3≤x) (n : ℕ) : (x+1)*(n+2)≤x^(n+2) := by
  induction n with
  | zero =>
    simp only [zero_add,pow_two]
    nlinarith
  | succ n ih =>
    rw [show n+1+2=(n+2)+1 by omega,pow_succ]
    have h1 := Nat.mul_le_mul_right x ih
    have h2 : (n+2)+1≤(n+2)*x := by nlinarith
    exact (Nat.mul_le_mul_left (x+1) h2).trans (by simpa [mul_assoc] using h1)

/-- Every odd prime-power layer of an odd source >=3 has a primitive
prime of twice that order. Elementary proof: remove the previous
plus-one factor; a nonprimitive divisor of the quotient must be the
layer prime and occurs at most once. The quotient is bigger than it. -/
theorem primitive_double_prime_power {q ell : ℕ} (hq : 3≤q) (hqo : Odd q)
    (he : ell.Prime) (heo : Odd ell) (i : ℕ) :
    ∃ r : ℕ,r.Prime ∧ r≠2 ∧ r≠q ∧ orderOf (q:ZMod r)=2*ell^(i+1) := by
  let h := ell^i
  let x := q^h
  have hh : 0<h := pow_pos he.pos _
  have hx : 3≤x := by
    unfold x
    exact hq.trans (Nat.le_pow hh)
  have hxo : Odd x := hqo.pow
  have hell : 3≤ell := by
    have := he.two_le
    have := Nat.odd_iff.mp heo
    omega
  obtain ⟨C,hC⟩ := by
    have hdiv := heo.nat_add_dvd_pow_add_pow x 1
    simpa only [one_pow] using hdiv
  have hCL : ell<C := by
    have hBound : (x+1)*ell≤x^ell := by
      have h := linear_le_pow hx (ell-2)
      rwa [show ell-2+2=ell by omega] at h
    by_contra! h
    have h' := Nat.mul_le_mul_left (x+1) h
    omega
  have hC0 : 0<C := by omega
  have hG2 (y : ℕ) : G y 2=y+1 := by simp [G,Finset.sum_range_succ,add_comm]
  have hSplit : G (x^2) ell=G x ell*C := by
    have h1 := G_times (x:=x) (m:=2) (n:=ell)
    have h2 := G_times (x:=x) (m:=ell) (n:=2)
    rw [show ell*2=2*ell by ring] at h2
    rw [hG2] at h1 h2
    rw [h1,hC] at h2
    have hEq : (x+1)*G (x^2) ell=(x+1)*(G x ell*C) := by
      calc
        _=G x ell*((x+1)*C) := h2
        _=_ := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) hEq
  have hPrev {r : ℕ} (hr : r.Prime) (hrC : r∣C) (hrX : r∣x+1) : r=ell := by
    let _ : Fact r.Prime := ⟨hr⟩
    have hNeg : (x:ZMod r)=-1 := by
      have hz := (ZMod.natCast_eq_zero_iff (x+1) r).mpr hrX
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    have hPow : ((x^2:ℕ):ZMod r)=1 := by push_cast; rw [hNeg]; norm_num
    have hMod : x^2%r=1 := by
      have hm := (ZMod.natCast_eq_natCast_iff (x^2) 1 r).mp (by simpa using hPow)
      change x^2%r=1%r at hm
      exact hm.trans (Nat.mod_eq_of_lt hr.one_lt)
    have hd : r∣G (x^2) ell := hSplit.symm ▸ dvd_mul_of_dvd_right hrC _
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [G_mod_one hr.one_lt hMod] at hm
    exact (Nat.prime_dvd_prime_iff_eq hr he).mp (Nat.dvd_of_mod_eq_zero hm)
  have hEllBound : v ell C≤1 := by
    by_cases hd : ell∣C
    · let _ : Fact ell.Prime := ⟨he⟩
      have hD : ell∣x^ell+1 := hC ▸ dvd_mul_of_dvd_right hd _
      have hz := (ZMod.natCast_eq_zero_iff (x^ell+1) ell).mpr hD
      push_cast at hz
      rw [ZMod.pow_card] at hz
      have hNeg : (x:ZMod ell)=-1 := eq_neg_of_add_eq_zero_left hz
      have hPow : ((x^2:ℕ):ZMod ell)=1 := by push_cast; rw [hNeg]; norm_num
      have hMod : x^2%ell=1 := by
        have hm := (ZMod.natCast_eq_natCast_iff (x^2) 1 ell).mp (by simpa using hPow)
        change x^2%ell=1%ell at hm
        exact hm.trans (Nat.mod_eq_of_lt he.one_lt)
      have hX:1<x^2:=by nlinarith
      have hXD:ell∣x^2-1:=by
        have hE:x^2≡1 [MOD ell]:=by
          change x^2%ell=1%ell
          rwa [Nat.mod_eq_of_lt he.one_lt]
        exact (Nat.modEq_iff_dvd' hX.le).mp hE.symm
      have hNot:¬ell∣x^2:=by intro hh;have hZ:=Nat.mod_eq_zero_of_dvd hh;omega
      have hLTE:=lte_pow_sub_one he heo hX hXD hNot he.pos.ne'
      rw [←G_sub_one (x^2) ell hX.le] at hLTE
      change v ell ((x^2-1)*G (x^2) ell)=v ell (x^2-1)+v ell ell at hLTE
      rw [v_mul (by omega :0<x^2-1) (Gpos _ _ he.pos)] at hLTE
      have hVal:v ell (G (x^2) ell)=v ell ell:=by omega
      have hSelf : v ell ell=1 := he.factorization_self
      rw [hSelf] at hVal
      rw [hSplit,v_mul (Gpos x ell he.pos) hC0] at hVal
      omega
    · rw [show v ell C=0 from Nat.factorization_eq_zero_of_not_dvd hd]
      decide
  have hExists : ∃ r : ℕ,r.Prime ∧ r∣C ∧ r≠ell := by
    by_contra! h
    have hEq : C=ell^(v ell C) := by
      apply Nat.eq_of_factorization_eq hC0.ne' (pow_pos he.pos _).ne'
      intro r
      change v r C=v r (ell^(v ell C))
      rw [v_qpow he]
      by_cases hr : r=ell
      · subst r; simp
      · rw [if_neg hr]
        by_cases hPr : r.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd (fun hd=>hr (h r hPr hd))
        · exact Nat.factorization_eq_zero_of_not_prime _ hPr
    have hLe := Nat.pow_le_pow_right he.pos hEllBound
    rw [←hEq,pow_one] at hLe
    omega
  obtain ⟨r,hr,hrC,hrE⟩ := hExists
  have hNo : ¬r∣x+1 := fun hd=>hrE (hPrev hr hrC hd)
  have hr2 : r≠2 := by
    intro h2
    subst r
    exact hNo (Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp hxo; omega))
  have hDiv : r∣q^(ell^(i+1))+1 := by
    have hd : r∣x^ell+1 := hC ▸ dvd_mul_of_dvd_right hrC _
    simpa [x,h,pow_succ,pow_mul] using hd
  have hrq : r≠q := by
    intro hEq
    subst r
    have hh := Nat.mod_eq_zero_of_dvd hDiv
    rw [Nat.add_mod,Nat.pow_mod,Nat.mod_self,zero_pow (pow_pos he.pos _).ne',
      Nat.mod_eq_of_lt (by omega : 1<q)] at hh
    simp [Nat.mod_eq_of_lt (by omega : 1<q)] at hh
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : Fact (2<r) := ⟨by have := hr.two_le; omega⟩
  have hNeg : (q:ZMod r)^(ell^(i+1))=-1 := by
    have hz := (ZMod.natCast_eq_zero_iff (q^(ell^(i+1))+1) r).mpr hDiv
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hPowOne : (q:ZMod r)^(2*ell^(i+1))=1 := by rw [mul_comm,pow_mul,hNeg]; norm_num
  have hOrd : orderOf (q:ZMod r)=2*ell^(i+1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (Nat.mul_pos (by decide) (pow_pos he.pos _)) hPowOne
    intro s hs hsD
    rcases hs.dvd_mul.mp hsD with h2|hE
    · have hEq := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h2
      subst s
      rw [Nat.mul_div_cancel_left _ (by decide : 0<2),hNeg]
      exact ZMod.neg_one_ne_one
    · have hEq := (Nat.prime_dvd_prime_iff_eq hs he).mp (hs.dvd_of_dvd_pow hE)
      subst s
      have heq : 2*ell^(i+1)/ell=2*ell^i := by rw [pow_succ,←mul_assoc,Nat.mul_div_cancel _ he.pos]
      rw [heq,mul_comm,pow_mul]
      intro hh2
      rcases sq_eq_one_iff.mp hh2 with hOne|hMinus
      · rw [pow_succ,pow_mul,hOne,one_pow] at hNeg
        exact ZMod.neg_one_ne_one hNeg.symm
      · apply hNo
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        change ((x+1:ℕ):ZMod r)=0
        push_cast [x,h]
        rw [hMinus]
        norm_num
  exact ⟨r,hr,hr2,hrq,hOrd⟩

#print axioms linear_le_pow
#print axioms primitive_double_prime_power
end PrimitiveLayerSupply
