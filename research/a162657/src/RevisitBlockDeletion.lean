import RevisitOptimalNormalForm
namespace RevisitBlockDeletion
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 9000000

def num (H:ℕ):ℕ:=sig H/Nat.gcd H (sig H)
def den (H:ℕ):ℕ:=H/Nat.gcd H (sig H)

theorem numerator_pos {H:ℕ} (hH:0<H):0<num H:=by
  unfold num
  exact Nat.div_pos (Nat.le_of_dvd (sig_pos hH) (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ hH)

theorem denominator_pos {H:ℕ} (hH:0<H):0<den H:=by
  unfold den
  exact Nat.div_pos (Nat.le_of_dvd hH (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hH)

theorem denominator_dvd (H:ℕ):den H∣H:=Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

/-- Exact block deletion criterion. A previously inserted coprime
block H can be removed iff the reduced numerator of σ(H)/H
divides current stock. This can delete coupled groups even when
every individual row is rigid. -/
theorem delete_iff {n R H Z:ℕ} (hR:0<R) (hH:0<H) (hZ:0<Z)
    (hC:R.Coprime H) (hEq:n*sig (R*H)=R*H*Z):
    (∃W:ℕ,0<W∧n*sig R=R*W)↔num H∣Z:=by
  let c:=Nat.gcd H (sig H)
  have hc:0<c:=Nat.gcd_pos_of_pos_left _ hH
  have hA:num H*c=sig H:=Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hB:den H*c=H:=Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hAB:(num H).Coprime (den H):=(Nat.coprime_div_gcd_div_gcd hc).symm
  have hRow:(n*sig R)*num H=R*den H*Z:=by
    apply Nat.eq_of_mul_eq_mul_right hc
    calc
      _=n*sig R*(num H*c):=by ring
      _=n*sig (R*H):=by rw [hA,sigmul hC];ring
      _=R*H*Z:=hEq
      _=R*(den H*c)*Z:=congrArg (fun t=>R*t*Z) hB.symm
      _=R*den H*Z*c:=by ring
  constructor
  · rintro ⟨W,hW,hLedger⟩
    have hh:W*num H=den H*Z:=by
      apply Nat.eq_of_mul_eq_mul_left hR
      calc
        _=(R*W)*num H:=by ring
        _=(n*sig R)*num H:=by rw [hLedger]
        _=R*den H*Z:=hRow
        _=_:=by ring
    have hD:num H∣den H*Z:=⟨W,by rw [←hh];ring⟩
    exact hAB.dvd_of_dvd_mul_left hD
  · intro hD
    obtain ⟨U,hU⟩:=hD
    have hU0:0<U:=by
      by_contra! h
      have he:U=0:=by omega
      rw [he,mul_zero] at hU;omega
    refine ⟨U*den H,Nat.mul_pos hU0 (denominator_pos hH),?_⟩
    apply Nat.eq_of_mul_eq_mul_right (numerator_pos hH)
    calc
      _=R*den H*Z:=hRow
      _=R*(U*den H)*num H:=by rw [hU];ring

theorem delete_ledger {n R H Z:ℕ} (hR:0<R) (hH:0<H) (hZ:0<Z)
    (hC:R.Coprime H) (hEq:n*sig (R*H)=R*H*Z) (hPay:num H∣Z):
    ∃U:ℕ,0<U∧Z=num H*U∧n*sig R=R*(den H*U):=by
  obtain ⟨W,hW,hL⟩:=(delete_iff hR hH hZ hC hEq).mpr hPay
  obtain ⟨U,hU⟩:=hPay
  have hU0:0<U:=by
    by_contra! h
    have he:U=0:=by omega
    rw [he,mul_zero] at hU
    omega
  have hc:0<Nat.gcd H (sig H):=Nat.gcd_pos_of_pos_left _ hH
  have hA:num H*Nat.gcd H (sig H)=sig H:=Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hB:den H*Nat.gcd H (sig H)=H:=Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hEqW:W=den H*U:=by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hR (sig_pos hH))
    calc
      _= (R*W)*sig H:=by ring
      _= (n*sig R)*sig H:=by rw [hL]
      _=n*sig (R*H):=by rw [sigmul hC];ring
      _=R*H*Z:=hEq
      _=R*H*(num H*U):=by rw [hU]
      _=R*(den H*Nat.gcd H (sig H))*(num H*U):=congrArg (fun t=>R*t*(num H*U)) hB.symm
      _=R*(num H*Nat.gcd H (sig H))*(den H*U):=by ring
      _=R*sig H*(den H*U):=by rw [hA]
  exact ⟨U,hU0,hU,by rwa [←hEqW]⟩

/-- Deleting an off-target coprime block never restores a
cleared target, and can remove all surplus at p if the block
contains all residual p-credit. -/
theorem delete_protected {n R H Z:ℕ} (hR:0<R) (hH:0<H) (hZ:0<Z)
    (hC:R.Coprime H) (hEq:n*sig (R*H)=R*H*Z)
    (hOff:n.Coprime H) (hPay:num H∣Z):
    ∃W:ℕ,0<W∧n*sig R=R*W∧
      (∀ p : ℕ, p.Prime → p ∣ n → v p W=v p Z-v p (num H)):=by
  obtain ⟨U,hU,hUZ,hL⟩:=delete_ledger hR hH hZ hC hEq hPay
  have hB:=denominator_pos hH
  have hA:=numerator_pos hH
  refine ⟨den H*U,Nat.mul_pos hB hU,hL,?_⟩
  intro p hp hPN
  have hPNH:p.Coprime H:=hOff.of_dvd_left hPN
  have hC':p.Coprime (den H):=hPNH.of_dvd_right (denominator_dvd H)
  have hV:v p (den H)=0:=factorization_coprime_zero hp hC'
  rw [v_mul hB hU,hV,zero_add,hUZ,v_mul hA hU]
  omega

#print axioms delete_iff
#print axioms delete_protected
end RevisitBlockDeletion
