import RevisitNeutralPeriod
import UniformOddTowerSize
namespace RevisitSharpPeriod
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformOddTowerSize UniformPoweredDescendantSteering
set_option maxHeartbeats 9000000

/-- For one protected odd prime r, the exact return gate d gives
a much shorter neutral period d*r^(max(0,v_r G_s(L)+1-c)).
Here c is the base credit at d. Once r is cleared, any update
by a multiple preserves its old credit and hence keeps it clear. -/
theorem sharp_period {r s L:ℕ} (hr:r.Prime) (hr2:r≠2) (hs:s.Prime) (hne:s≠r) (hL:0<L):
    ∃d T:ℕ,2≤d∧0<T∧T=d*r^(v r (G s L)+1-v r (G s d))∧
      (∀δ:ℕ,T∣δ→v r (G s (L+δ))=v r (G s L))∧
      (d∣L→T∣r*L)∧(¬d∣L→T=d):=by
  obtain ⟨d,hd,hGate⟩:=OneCarrierWindow.exact_gate hs hr hne
  have hd0:0<d:=by omega
  have hD:r∣G s d:=(hGate d).mpr (dvd_refl _)
  let c:=v r (G s d)
  let t:=v r (G s L)
  let k:=t+1-c
  let T:=d*r^k
  have hc:0<c:=hr.factorization_pos_of_dvd (Gpos _ _ hd0).ne' hD
  have hT:0<T:=Nat.mul_pos hd0 (pow_pos hr.pos _)
  have hDT:d∣T:=dvd_mul_right _ _
  have hCarry:=carry_active hr hr2 hs.one_lt hd0 hT hD hDT
  have hTK:T/d=r^k:=Nat.mul_div_cancel_left _ hd0
  rw [hTK,v_qpow hr] at hCarry
  simp at hCarry
  have hC:T=d*r^k:=rfl
  have hLe:t+1≤v r (G s T):=by unfold k t c at *;omega
  have hDiv:r^(t+1)∣G s T:=(hr.pow_dvd_iff_le_factorization (Gpos _ _ hT).ne').mpr hLe
  refine ⟨d,T,hd,hT,rfl,?_,?_,?_⟩
  · intro δ hδ
    have hSum:G s T∣G s δ:=by
      obtain ⟨j,hj⟩:=hδ
      rw [hj,G_times (x:=s) (m:=T) (n:=j)]
      exact dvd_mul_right (G s T) (G (s^T) j)
    have hMul:r^(t+1)∣s^L*G s δ:=dvd_mul_of_dvd_right (hDiv.trans hSum) _
    have hAdd (j:ℕ):G s (L+j)=G s L+s^L*G s j:=by
      induction j with
      | zero=>simp [G]
      | succ j ih=>rw [show L+(j+1)=L+j+1 by omega,Gsucc,Gsucc,ih,pow_add];ring
    rw [hAdd]
    exact RevisitNeutralPeriod.valuation_add_high hr (Gpos _ _ hL) hMul
  · intro hActive
    obtain ⟨j,hj⟩:=hActive
    have hj0:0<j:=by by_contra! h;rw [show j=0 by omega,mul_zero] at hj;omega
    have hV:=carry_active hr hr2 hs.one_lt hd0 hL hD ⟨j,hj⟩
    rw [hj,Nat.mul_div_cancel_left _ hd0] at hV
    have hV':t=c+v r j:=by unfold t c;rw [hj];exact hV
    have hk:k=v r j+1:=by unfold k;omega
    have hPow:r^(v r j)∣j:=(hr.pow_dvd_iff_le_factorization hj0.ne').mpr le_rfl
    have hPow':r^k∣r*j:=by rw [hk,pow_succ,mul_comm];exact Nat.mul_dvd_mul_left r hPow
    unfold T
    rw [hj,show r*(d*j)=d*(r*j) by ring]
    exact Nat.mul_dvd_mul_left d hPow'
  · intro hInactive
    have hV:v r (G s L)=0:=Nat.factorization_eq_zero_of_not_dvd (fun h=>hInactive ((hGate _).mp h))
    have hk:k=0:=by unfold k t c;omega
    unfold T
    rw [hk,pow_zero,mul_one]

#print axioms sharp_period
end RevisitSharpPeriod
