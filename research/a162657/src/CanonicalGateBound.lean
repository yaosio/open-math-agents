import UniformOddTowerSize
namespace CanonicalGateBound
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 12000000

theorem val_succ_le {p k:ℕ} (hp:p.Prime) (hk:0<k):v p k+1≤k:=by
  have hPow:p^v p k≤k:=Nat.le_of_dvd hk ((hp.pow_dvd_iff_le_factorization hk.ne').mpr le_rfl)
  have hLin:∀ n:ℕ,n+1≤p^n:=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [pow_succ]
      have h:=Nat.mul_le_mul ih hp.two_le
      omega
  exact (hLin _).trans hPow

/-- In the common base-unit case, a length L produces at most L/d
units of incoming charge, including all high valuations. -/
theorem gate_linear {p q d L:ℕ} (hp:p.Prime) (hp2:p≠2) (hq:1<q)
    (hd:0<d) (hL:0<L) (hGate:∀l,p∣G q l↔d∣l) (hUnit:v p (G q d)=1):
    d*v p (G q L)≤L:=by
  by_cases h:d∣L
  · obtain ⟨k,hk⟩:=h
    have hk0:0<k:=by by_contra! hn;rw [show k=0 by omega,mul_zero] at hk;omega
    have hCarry:=UniformOddTowerSize.carry_active hp hp2 hq hd hL ((hGate d).mpr (dvd_refl _)) ⟨k,hk⟩
    rw [hUnit,hk,Nat.mul_div_cancel_left k hd] at hCarry
    rw [hk,hCarry]
    exact Nat.mul_le_mul_left _ (by simpa [add_comm] using val_succ_le hp hk0)
  · have hz:v p (G q L)=0:=Nat.factorization_eq_zero_of_not_dvd (fun h' => h ((hGate L).mp h'))
    rw [hz,mul_zero];omega

#print axioms gate_linear
end CanonicalGateBound
