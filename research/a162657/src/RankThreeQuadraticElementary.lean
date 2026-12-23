import RankThreeSaturationHigh
namespace RankThreeQuadraticElementary
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open RankThreeSaturationHigh
set_option maxHeartbeats 18000000

/-- No quadratic repunit of a Mersenne prime is a proper odd
prime power. This restricted claim is elementary, unlike the
general Nagell–Ljunggren theorem. -/
theorem mersenne_quadratic {r s u e:ℕ} (hr:r.Prime) (hs:s.Prime)
    (hr2:r≠2) (hrs:r<s) (hu:2≤u) (he:2≤e)
    (hS:s+1=2^u) (hG:G s 3=r^e):False:=by
  have hEq:s=2^u-1:=by omega
  rcases Nat.even_or_odd u with hEven|hOdd
  · obtain ⟨k,hk⟩:=hEven
    have hk0:0<k:=by omega
    let X:ℕ:=2^k
    have hX:2≤X:=Nat.le_self_pow hk0.ne' _
    have hFac:s=(X-1)*(X+1):=by
      rw [hEq,show u=k*2 by omega,pow_mul]
      change X^2-1=(X-1)*(X+1)
      zify [show 1≤X by omega,show 1≤X^2 by nlinarith]
      ring
    have hD:X-1∣s:=by rw [hFac];exact dvd_mul_right _ _
    rcases (Nat.dvd_prime hs).mp hD with h1|h2
    · have hX2:X=2:=by omega
      have hk1:k=1:=Nat.pow_right_injective (by decide :1<(2:ℕ)) hX2
      have hs3:s=3:=by rw [hFac,hX2]
      have hr3:=hr.two_le
      omega
    · rw [h2] at hFac
      have hh:s*1=s*(X+1):=by simpa using hFac
      have heq:=Nat.eq_of_mul_eq_mul_left hs.pos hh
      omega
  · obtain ⟨k,hk⟩:=hOdd
    have hp:(2:ℕ)^u%3=2:=by
      rw [hk,pow_succ,pow_mul]
      have h4:(2:ℕ)^2%3=1:=by decide
      rw [Nat.mul_mod,Nat.pow_mod,h4,one_pow];decide
    have hsM:s%3=1:=by
      have hh:=congrArg (fun n:ℕ=>n%3) hS
      rw [Nat.add_mod,hp] at hh
      omega
    let j:=s/3
    have hsj:s=3*j+1:=by unfold j;have hh:=Nat.mod_add_div s 3;omega
    have hGform:G s 3=9*(j^2+j)+3:=by
      have hh:G s 3=s^2+s+1:=by simp [G,Finset.sum_range_succ];ring
      rw [hh,hsj]
      ring
    have h3:3∣r^e:=by
      rw [←hG,hGform]
      exact Nat.dvd_add ((by decide :3∣(9:ℕ)).trans (dvd_mul_right _ _)) (dvd_refl _)
    have hr3:r=3:=(Nat.prime_dvd_prime_iff_eq (by decide :Nat.Prime 3) hr).mp ((by decide :Nat.Prime 3).dvd_of_dvd_pow h3) |>.symm
    have h9:9∣r^e:=by rw [hr3];exact Nat.pow_dvd_pow 3 he
    rw [←hG,hGform] at h9
    have hBad:=Nat.dvd_sub h9 (dvd_mul_right (9:ℕ) (j^2+j))
    rw [Nat.add_sub_cancel_left] at hBad
    exact (by decide :¬9∣(3:ℕ)) hBad

/-- Third exponent two cannot saturate two other rows. The
saturation identity itself forces the Nagell–Ljunggren base
to be Mersenne, after which a short congruence argument suffices. -/
theorem no_quadratic {r s u w:ℕ} (hr:r.Prime) (hs:s.Prime) (hr2:r≠2) (hs2:s≠2)
    (hrs:r<s) (hu:2≤u) (h:Core (2^u) (r^w) s 2):False:=by
  let A:=2^u
  let B:=r^w
  let Gs:=G s 3
  have hA:4≤A:=by simpa [A] using Nat.pow_le_pow_right (by decide :0<(2:ℕ)) hu
  have hGs:0<Gs:=Gpos s 3 (by decide)
  have hD:Gs∣A*B:=core_dvd hs h
  have hO:Odd Gs:=by unfold Gs;rw [Nat.odd_iff,G_mod_one (by decide :1<(2:ℕ)) (hs.eq_two_or_odd.resolve_left hs2)]
  have hC:Gs.Coprime A:=((Nat.prime_two.coprime_iff_not_dvd).mpr (fun h=>(Nat.not_even_iff_odd.mpr hO) (even_iff_two_dvd.mpr h))).symm.pow_right _
  have hD':Gs∣B:=hC.dvd_of_dvd_mul_left hD
  obtain ⟨e,heW,he⟩:=(Nat.dvd_prime_pow hr).mp hD'
  have hG:s^2+s+1=Gs:=by unfold Gs;simp [G,Finset.sum_range_succ];ring
  have hE:2≤e:=by
    by_contra! he'
    have he1:r^e≤r:=by simpa using Nat.pow_le_pow_right hr.pos (show e≤1 by omega)
    rw [←he,←hG] at he1
    have hsN:=hs.two_le
    nlinarith
  let L:=r^(w-e)
  have hL:0<L:=pow_pos hr.pos _
  have hB:B=L*Gs:=by unfold B L;rw [he,←pow_add,Nat.sub_add_cancel heW]
  unfold Core at h
  change (A-1)*(B-1)*Gs=A*B*s^2 at h
  rw [hB] at h
  have hCancel:(A-1)*(L*Gs-1)*Gs=(A*L*s^2)*Gs:=by
    exact h.trans (by ring)
  have hCore: (A-1)*(L*Gs-1)=A*L*s^2:=Nat.eq_of_mul_eq_mul_right hGs hCancel
  have hEq:(A-1)*(L*(s+1)-1)=L*s^2:=by
    rw [←hG] at hCore
    zify [show 1≤A by omega,show 1≤L*(s^2+s+1) from Nat.mul_pos hL (by omega),show 1≤L*(s+1) from Nat.mul_pos hL (Nat.succ_pos s)] at hCore ⊢
    linear_combination hCore
  have hT:0<L*(s+1)-1:=by have hsN:=hs.two_le; nlinarith
  have hLD:L∣A-1:=by
    have hD:L∣(A-1)*(L*(s+1)-1):=by rw [hEq];exact dvd_mul_right _ _
    have hLC:L.Coprime (L*(s+1)-1):=by
      by_cases h0:w-e=0
      · unfold L;rw [h0,pow_zero];exact Nat.coprime_one_left _
      · have hR:r∣L:=dvd_pow_self _ h0
        have hNo:¬r∣L*(s+1)-1:=by
          intro hh
          have h1:=Nat.dvd_sub (dvd_mul_of_dvd_left hR (s+1)) hh
          rw [show L*(s+1)-(L*(s+1)-1)=1 by omega] at h1
          exact hr.not_dvd_one h1
        exact ((hr.coprime_iff_not_dvd).mpr hNo).pow_left _
    exact hLC.dvd_of_dvd_mul_right hD
  obtain ⟨K,hK⟩:=hLD
  have hFinal:K*(L*(s+1)-1)=s^2:=by
    rw [hK,mul_assoc] at hEq
    exact Nat.eq_of_mul_eq_mul_left hL hEq
  by_cases hL1:L=1
  · have hK':K=s:=by
      rw [hL1,one_mul,show s+1-1=s by omega,pow_two] at hFinal
      exact Nat.eq_of_mul_eq_mul_right hs.pos hFinal
    have hS:s+1=A:=by rw [hL1,one_mul,hK'] at hK;omega
    exact mersenne_quadratic hr hs hr2 hrs hu hE hS he
  · have hTgt:s<L*(s+1)-1:=by
      have hL2:2≤L:=by omega
      have hh:=Nat.mul_le_mul_right (s+1) hL2
      omega
    have hTD:L*(s+1)-1∣s^2:=by rw [←hFinal];exact dvd_mul_left _ _
    obtain ⟨k,hk,hTpow⟩:=(Nat.dvd_prime_pow hs).mp hTD
    have hk2:k=2:=by
      by_contra hn
      have hh:k≤1:=by omega
      have hPow:s^k≤s:=by simpa using Nat.pow_le_pow_right hs.pos hh
      omega
    rw [hk2] at hTpow
    have hPlus:L*(s+1)=s^2+1:=by omega
    have hD1:s+1∣s^2+1:=hPlus ▸ dvd_mul_left _ _
    have hD2:s+1∣s^2-1:=by
      rw [show s^2-1=(s+1)*(s-1) by
        zify [show 1≤s by omega,show 1≤s^2 by nlinarith]
        ring]
      exact dvd_mul_right _ _
    have hD3:=Nat.dvd_sub hD1 hD2
    rw [show s^2+1-(s^2-1)=2 by have hh:0<s^2:=pow_pos hs.pos _;omega] at hD3
    have hh:=Nat.le_of_dvd (by decide :0<(2:ℕ)) hD3
    have hsN:=hs.two_le
    omega

#print axioms mersenne_quadratic
#print axioms no_quadratic
end RankThreeQuadraticElementary
