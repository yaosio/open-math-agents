import RevisitPaidTransition
namespace RevisitDivisorMove
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformPoweredDescendantSteering
set_option maxHeartbeats 9000000

/-- The geometric-sum sequence is a strong divisibility sequence. -/
theorem geom_gcd {p a b:ℕ} (hp:2≤p):Nat.gcd (G p a) (G p b)=G p (Nat.gcd a b):=by
  have hP:0<p-1:=by omega
  apply Nat.eq_of_mul_eq_mul_left hP
  rw [←Nat.gcd_mul_left]
  have hA:(p-1)*G p a=p^a-1:=by
    simpa [mul_comm] using G_sub_one p a (by omega :1≤p)
  have hB:(p-1)*G p b=p^b-1:=by
    simpa [mul_comm] using G_sub_one p b (by omega :1≤p)
  have hC:(p-1)*G p (Nat.gcd a b)=p^(Nat.gcd a b)-1:=by
    simpa [mul_comm] using G_sub_one p (Nat.gcd a b) (by omega :1≤p)
  rw [hA,hB,hC,Nat.pow_sub_one_gcd_pow_sub_one]

theorem gcd_add_right (L d:ℕ):Nat.gcd L (L+d)=Nat.gcd L d:=by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have hh:=Nat.dvd_sub (Nat.gcd_dvd_right L (L+d)) (Nat.gcd_dvd_left L (L+d))
    simpa using hh
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

/-- A legal arbitrary Δ move always permits the shorter positive
move g=gcd(L,Δ), where L is the old geometric length. -/
theorem gcd_move {p L d Z:ℕ} (hp:p.Prime) (hL:0<L) (hd:0<d)
    (hPay:p^d∣Z) (hLegal:p^d*G p L∣Z*G p (L+d)):
    let g:=Nat.gcd L d
    0<g∧g≤d∧g∣L∧p^g∣Z∧p^g*G p L∣Z*G p (L+g):=by
  let g:=Nat.gcd L d
  have hg:0<g:=Nat.gcd_pos_of_pos_left _ hL
  have hgL:g∣L:=Nat.gcd_dvd_left _ _
  have hgd:g∣d:=Nat.gcd_dvd_right _ _
  have hgLe:g≤d:=Nat.le_of_dvd hd hgd
  have hPayg:p^g∣Z:=(pow_dvd_pow p hgLe).trans hPay
  have hA:G p L∣Z*G p (L+d):=(dvd_mul_left _ _).trans hLegal
  have hD:G p L∣Nat.gcd (Z*G p L) (Z*G p (L+d)):=
    Nat.dvd_gcd (dvd_mul_left _ _) hA
  rw [Nat.gcd_mul_left,geom_gcd hp.two_le,gcd_add_right] at hD
  have hgSum:G p g∣G p (L+g):=by
    obtain ⟨k,hk⟩:=Nat.dvd_add hgL (dvd_refl g)
    rw [hk]
    exact period_funding (dvd_refl _)
  have hA':G p L∣Z*G p (L+g):=hD.trans (Nat.mul_dvd_mul_left Z hgSum)
  have hC:(G p L).Coprime (p^g):=RankThreeSaturationHigh.geom_coprime_pow hp hL
  have hBoth:p^g*G p L∣Z*G p (L+g):=hC.symm.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left hPayg _) hA'
  exact ⟨hg,hgLe,hgL,hPayg,hBoth⟩

#print axioms geom_gcd
#print axioms gcd_move
end RevisitDivisorMove
