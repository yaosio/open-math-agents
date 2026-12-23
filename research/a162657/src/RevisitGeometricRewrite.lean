import RevisitCanonicalWalk
namespace RevisitGeometricRewrite
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformPoweredDescendantSteering
set_option maxHeartbeats 9000000

/-- A divisor-only update L→L+d has an exact pure-stock rewrite:
consume p^d times the old geometric quotient and produce the new
geometric quotient. The quotients are coprime. -/
theorem rewrite_iff {p L d Z:ℕ} (hp:p.Prime) (hd:0<d) (hL:d∣L):
    p^d*G p L∣Z*G p (L+d) ↔
      p^d*(G p L/G p d)∣Z:=by
  let C:=G p d
  let U:=G p L/C
  let V:=G p (L+d)/C
  have hC:0<C:=Gpos _ _ hd
  have hCL:C∣G p L:=by
    obtain ⟨k,hk⟩:=hL
    rw [hk]
    exact period_funding (dvd_refl _)
  have hCL':C∣G p (L+d):=by
    obtain ⟨k,hk⟩:=Nat.dvd_add hL (dvd_refl d)
    rw [hk]
    exact period_funding (dvd_refl _)
  have hA:G p L=C*U:=(Nat.mul_div_cancel' hCL).symm
  have hB:G p (L+d)=C*V:=(Nat.mul_div_cancel' hCL').symm
  have hgcd:Nat.gcd (G p L) (G p (L+d))=C:=by
    rw [RevisitDivisorMove.geom_gcd hp.two_le,RevisitDivisorMove.gcd_add_right]
    rw [Nat.gcd_eq_right_iff_dvd.mpr hL]
  have hUV:U.Coprime V:=by
    show Nat.gcd U V=1
    rw [hA,hB,Nat.gcd_mul_left] at hgcd
    apply Nat.eq_of_mul_eq_mul_left hC
    simpa using hgcd
  have hV:V∣G p (L+d):=by rw [hB];exact dvd_mul_left _ _
  have hCV:(p^d).Coprime V:=(RankThreeSaturationHigh.geom_coprime_pow hp (by omega:0<L+d)).symm.of_dvd_right hV
  have hBoth:(p^d*U).Coprime V:=hCV.mul_left hUV
  change p^d*G p L∣Z*G p (L+d) ↔ p^d*U∣Z
  constructor
  · rintro ⟨k,hk⟩
    have hEq:C*(Z*V)=C*((p^d*U)*k):=by
      calc
        _=Z*(C*V):=by ring
        _=Z*G p (L+d):=by rw [←hB]
        _=(p^d*G p L)*k:=hk
        _=_:=by rw [hA];ring
    have hh:(p^d*U)∣Z*V:=⟨k,Nat.eq_of_mul_eq_mul_left hC hEq⟩
    exact hBoth.dvd_of_dvd_mul_right hh
  · rintro ⟨k,hk⟩
    refine ⟨k*V,?_⟩
    rw [hk,hA,hB]
    ring

/-- The consequent residual can be expressed with only exact stock
division and one multiplication. No recomputation of the old sigma. -/
theorem rewrite_ledger {p L d Z:ℕ} (_hp:p.Prime) (_hd:0<d) (hL:d∣L)
    (hPay:p^d*(G p L/G p d)∣Z):
    Z*G p (L+d)=(Z/(p^d*(G p L/G p d))*(G p (L+d)/G p d))*p^d*G p L:=by
  let C:=G p d
  let U:=G p L/C
  let V:=G p (L+d)/C
  have hCL:C∣G p L:=by obtain ⟨k,hk⟩:=hL;rw [hk];exact period_funding (dvd_refl _)
  have hCL':C∣G p (L+d):=by obtain ⟨k,hk⟩:=Nat.dvd_add hL (dvd_refl d);rw [hk];exact period_funding (dvd_refl _)
  have hA:G p L=C*U:=(Nat.mul_div_cancel' hCL).symm
  have hB:G p (L+d)=C*V:=(Nat.mul_div_cancel' hCL').symm
  have hZ:Z/(p^d*U)*(p^d*U)=Z:=Nat.div_mul_cancel hPay
  change Z*G p (L+d)= (Z/(p^d*U)*V)*p^d*G p L
  rw [hA,hB]
  conv_lhs => rw [←hZ]
  ring

/-- Consecutive geometric quotients have the form D+1, where D is
the composite divisor of stock consumed by the move. Thus revisits
are literally replacements of a divisor of Z by its successor. -/
theorem quotient_successor {p L d:ℕ} (hd:0<d) (hL:d∣L):
    G p (L+d)/G p d=p^d*(G p L/G p d)+1:=by
  have hC:0<G p d:=Gpos _ _ hd
  have hCL:G p d∣G p L:=by obtain ⟨k,hk⟩:=hL;rw [hk];exact period_funding (dvd_refl _)
  have hCL':G p d∣G p (L+d):=by obtain ⟨k,hk⟩:=Nat.dvd_add hL (dvd_refl d);rw [hk];exact period_funding (dvd_refl _)
  have hGeom (t:ℕ):G p (d+t)=G p d+p^d*G p t:=by
    induction t with
    | zero=>simp [G]
    | succ t ih=>rw [show d+(t+1)=d+t+1 by omega,Gsucc,Gsucc,ih,pow_add];ring
  apply Nat.eq_of_mul_eq_mul_left hC
  rw [Nat.mul_div_cancel' hCL']
  calc
    _=G p d+p^d*G p L:=by rw [Nat.add_comm L d,hGeom]
    _=G p d*(p^d*(G p L/G p d)+1):=by
      rw [mul_add,mul_one,mul_comm (G p d) (p^d*(G p L/G p d))]
      rw [mul_assoc, mul_comm (G p L/G p d) (G p d),Nat.mul_div_cancel' hCL]
      ring

/-- In the simplified game a legal move is Z→Z+Z/D with
D=p^d G_p(L)/G_p(d), d positive dividing L and D dividing Z. -/
theorem successor_ledger {p L d Z:ℕ} (hp:p.Prime) (hd:0<d) (hL:d∣L)
    (hPay:p^d*(G p L/G p d)∣Z):
    let D:=p^d*(G p L/G p d)
    Z*G p (L+d)=(Z+Z/D)*p^d*G p L:=by
  let D:=p^d*(G p L/G p d)
  have h:=rewrite_ledger hp hd hL hPay
  rw [quotient_successor hd hL] at h
  change Z*G p (L+d)=(Z/D*(D+1))*p^d*G p L at h
  have hZD:Z/D*D=Z:=Nat.div_mul_cancel hPay
  rw [mul_add,mul_one,hZD] at h
  exact h

#print axioms rewrite_iff
#print axioms rewrite_ledger
#print axioms quotient_successor
#print axioms successor_ledger
end RevisitGeometricRewrite
