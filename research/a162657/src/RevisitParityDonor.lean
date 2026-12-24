import PrimitiveLayerSupply
namespace RevisitParityDonor
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 12000000

/-- A number 3 mod 4 has an odd prime factor 3 mod 4. -/
theorem exists_prime_three_mod_four {n:ℕ} (hn:n%4=3):∃r:ℕ,r.Prime∧r∣n∧r%4=3:=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    obtain ⟨r,hr,hD⟩:=Nat.exists_prime_and_dvd (show n≠1 by omega)
    by_cases hr4:r%4=3
    · exact ⟨r,hr,hD,hr4⟩
    have hr2:r≠2:=by
      intro heq
      subst r
      have hh:=Nat.mod_eq_zero_of_dvd hD
      have he:=Nat.mod_mod_of_dvd n (by decide:2∣4)
      omega
    have hr1:r%4=1:=by
      rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp (hr.odd_of_ne_two hr2)) with h1|h3
      · exact h1
      · contradiction
    obtain ⟨D,hD'⟩:=hD
    have hPos:0<D:=by
      by_contra! hNo
      have hz:D=0:=by omega
      rw [hz,mul_zero] at hD'
      omega
    have hLt:D<n:=by
      have hh:=Nat.mul_lt_mul_of_pos_right hr.one_lt hPos
      rw [one_mul,←hD'] at hh
      exact hh
    have hMod:D%4=3:=by
      rw [hD',Nat.mul_mod,hr1,one_mul,Nat.mod_mod] at hn
      exact hn
    obtain ⟨s,hs,hsD,hs4⟩:=ih D hLt hMod
    exact ⟨s,hs,hsD.trans (hD' ▸ dvd_mul_left _ _),hs4⟩

theorem primitive_three_mod_four {q ell : ℕ} (hq : 3≤q) (hqo : Odd q)
    (hq4:q%4=1) (he : ell.Prime) (heo : Odd ell) (he4:ell%4=3)
    (hBase:ell∣q+1) (i : ℕ) :
    ∃ r : ℕ,r.Prime ∧ r≠2 ∧ r≠q ∧ r%4=3 ∧ orderOf (q:ZMod r)=2*ell^(i+1) := by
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
      have h := PrimitiveLayerSupply.linear_le_pow hx (ell-2)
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
  have hx4:x%4=1:=by unfold x;rw [Nat.pow_mod,hq4,one_pow];decide
  have hx8:x%8=1∨x%8=5:=by
    have hh:=Nat.mod_mod_of_dvd x (by decide:4∣8)
    have hLt:=Nat.mod_lt x (by decide:0<8)
    omega
  have hxSq:x^2%8=1:=by
    rw [pow_two,Nat.mul_mod]
    rcases hx8 with hh|hh <;> rw [hh]
  have hPowMod:x^ell%8=x%8:=by
    obtain ⟨j,hj⟩:=heo
    rw [show ell=2*j+1 by omega,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,hxSq,one_pow]
    simp
  have hC4:C%4=1:=by
    have heq:=congrArg (fun n:ℕ=>n%8) hC
    rw [Nat.add_mod,hPowMod,Nat.mul_mod,Nat.add_mod] at heq
    have hxPlus:(x+1)%8=(x%8+1)%8:=by rw [Nat.add_mod]
    rw [hxPlus] at heq
    have hCmod:=Nat.mod_mod_of_dvd C (by decide:4∣8)
    have hLt:=Nat.mod_lt C (by decide:0<8)
    have hcCases:C%8=0∨C%8=1∨C%8=2∨C%8=3∨C%8=4∨C%8=5∨C%8=6∨C%8=7:=by omega
    rcases hx8 with hx8|hx8 <;> rw [hx8] at heq
    all_goals
      rcases hcCases with h|h|h|h|h|h|h|h
      all_goals first | (norm_num [h] at heq hCmod ⊢ <;> omega) | omega
  have helldiv:ell∣x+1:=by
    let _ : Fact ell.Prime:=⟨he⟩
    have hqneg:(q:ZMod ell)=-1:=by
      have hh:=(ZMod.natCast_eq_zero_iff (q+1) ell).mpr hBase
      push_cast at hh
      exact eq_neg_of_add_eq_zero_left hh
    have hhOdd:Odd h:=heo.pow
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [x]
    rw [hqneg,hhOdd.neg_one_pow]
    norm_num
  have hEllC:ell∣C:=by
    let _ : Fact ell.Prime:=⟨he⟩
    have hxneg:(x:ZMod ell)=-1:=by
      have hz:=(ZMod.natCast_eq_zero_iff (x+1) ell).mpr helldiv
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    have hxMod:x^2%ell=1:=by
      have hh:((x^2:ℕ):ZMod ell)=1:=by push_cast;rw [hxneg];norm_num
      have hm:=(ZMod.natCast_eq_natCast_iff (x^2) 1 ell).mp (by simpa using hh)
      change x^2%ell=1%ell at hm
      exact hm.trans (Nat.mod_eq_of_lt he.one_lt)
    have hDiv:ell∣G (x^2) ell:=by
      apply Nat.dvd_of_mod_eq_zero
      rw [G_mod_one he.one_lt hxMod,Nat.mod_self]
    rw [hSplit] at hDiv
    apply (he.dvd_mul.mp hDiv).resolve_left
    intro hh
    have hF:ell∣x^ell-1:=by rw [←G_sub_one x ell (by omega)];exact dvd_mul_of_dvd_right hh _
    have hF':((x^ell-1:ℕ):ZMod ell)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hF
    have hX:1≤x^ell:=Nat.one_le_pow _ _ (by omega)
    push_cast [Nat.cast_sub hX] at hF'
    rw [hxneg,heo.neg_one_pow] at hF'
    have hz:(2:ZMod ell)=0:=by linear_combination -hF'
    have hhD:ell∣2:=(ZMod.natCast_eq_zero_iff 2 ell).mp (by exact_mod_cast hz)
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hhD
  obtain ⟨D,hD⟩:=hEllC
  have hD0:0<D:=by
    by_contra! hh
    have hz:D=0:=by omega
    rw [hz,mul_zero] at hD
    omega
  have hNoEll:¬ell∣D:=by
    intro hh
    have hv:0<v ell D:=he.factorization_pos_of_dvd hD0.ne' hh
    rw [hD,v_mul he.pos hD0,show v ell ell=1 from he.factorization_self] at hEllBound
    omega
  have hD4:D%4=3:=by
    have hEq:=congrArg (fun n:ℕ=>n%4) hD
    rw [hC4,Nat.mul_mod,he4] at hEq
    have hLt:=Nat.mod_lt D (by decide:0<4)
    omega
  obtain ⟨r,hr,hrD,hr4⟩:=exists_prime_three_mod_four hD4
  have hrC:r∣C:=hrD.trans (hD ▸ dvd_mul_left _ _)
  have hrE:r≠ell:=fun heq=>hNoEll (heq ▸ hrD)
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
  exact ⟨r,hr,hr2,hrq,hr4,hOrd⟩


/-- If q=1 mod4, a donor r=3 mod4 of even order cannot
be congruent to -1 modulo q: reciprocity would make q a
quadratic residue modulo r, forcing its order to divide
the odd number (r-1)/2. -/
theorem quiet_prime_three_mod_four {q r k:ℕ} (hq:q.Prime) (hr:r.Prime)
    (hq4:q%4=1) (hr4:r%4=3) (hOrd:orderOf (q:ZMod r)=2*k):
    ¬q∣r+1:=by
  intro hh
  let _ : Fact q.Prime:=⟨hq⟩
  let _ : Fact r.Prime:=⟨hr⟩
  have hq2:q≠2:=by omega
  have hr2:r≠2:=by omega
  have hMod:(r:ℤ)%(q:ℤ)=(-1:ℤ)%(q:ℤ):=by
    obtain ⟨a,ha⟩:=hh
    have he:(r:ℤ)+1=(q:ℤ)*(a:ℤ):=by exact_mod_cast ha
    rw [show (r:ℤ)=(-1:ℤ)+(q:ℤ)*(a:ℤ) by linarith]
    simp [Int.add_emod]
  have hLeg:legendreSym q (r:ℤ)=1:=by
    calc
      _=legendreSym q ((r:ℤ)%(q:ℤ)):=legendreSym.mod _ _
      _=legendreSym q ((-1:ℤ)%(q:ℤ)):=by rw [hMod]
      _=legendreSym q (-1):=(legendreSym.mod _ _).symm
      _=1:=by rw [legendreSym.at_neg_one hq2,ZMod.χ₄_nat_one_mod_four hq4]
  have hS:legendreSym r (q:ℤ)=1:=(legendreSym.quadratic_reciprocity_one_mod_four hq4 hr2).trans hLeg
  have hPow:=(legendreSym.eq_pow r (q:ℤ)).symm
  rw [hS] at hPow
  have hOne:(q:ZMod r)^(r/2)=1:=by exact_mod_cast hPow
  have hD:=orderOf_dvd_of_pow_eq_one hOne
  rw [hOrd] at hD
  have hTwo:(2:ℕ)∣r/2:=(dvd_mul_right 2 k).trans hD
  have hz:=Nat.mod_eq_zero_of_dvd hTwo
  omega

#print axioms quiet_prime_three_mod_four
#print axioms exists_prime_three_mod_four
#print axioms primitive_three_mod_four
end RevisitParityDonor
