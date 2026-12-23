import UniformOddTowerClass
import DenominatorProjection
namespace FullFreshPrimeTower
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 12000000

theorem quiet_even {p q b:ℕ} (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (hMod:q≡p-1 [MOD p]) (hb:Even b): p.Coprime (sig (q^b)) :=by
  apply hp.coprime_iff_not_dvd.mpr
  have hMod':=hMod.add_right 1
  rw [Nat.sub_add_cancel hp.pos] at hMod'
  have hPay:p∣q+1:=Nat.modEq_zero_iff_dvd.mp (hMod'.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)))
  have hPay2:p∣G q 2:=by simpa [G,Finset.sum_range_succ,add_comm] using hPay
  obtain ⟨k,hk⟩:=hb
  rw [gpow hq,Gsucc,show b=2*k by omega]
  intro h
  have hx:p∣G q (2*k):=period_funding hPay2
  have hy:p∣q^(2*k):= by simpa using Nat.dvd_sub h hx
  have hC:=((Nat.coprime_primes hp hq).mpr hne).pow_right (2*k)
  have hG:=Nat.dvd_gcd (dvd_refl p) hy
  rw [hC.gcd_eq_one] at hG
  exact hp.not_dvd_one hG

/-- Every attained denominator has an entire prime-power tower for
all sufficiently large primes in one common coprime residue class.
The multiplier bound is linear in the target-smooth part of b+1. -/
theorem full_tower {P:Finset ℕ} (hP:PrimeSet P) (a:ℕ→ℕ) {w:ℕ}
    (hw:0<w) (hDen:Den w=PowProd P a):
    ∃ C N z B:ℕ,0<N ∧ z.Coprime N ∧ 0<B ∧
      ∀q, q.Prime→C<q→q≡z [MOD N]→ q∉P ∧
       ∀ b:ℕ,∃m,0<m ∧ Den m=q^b*PowProd P a ∧
       m≤(q^b*PowProd P a)*B*PowProd P (fun p=>v p (b+1)) :=by
  obtain ⟨C,N,z,B,hN,hz,hB,hClass⟩:=UniformOddTowerClass.uniform_class hP
  refine ⟨max C (max w (sig w)),N,z,max B w,hN,hz,hB.trans_le (le_max_left _ _),?_⟩
  intro q hq hqC hqZ
  obtain ⟨hqP,hMod,hOdd⟩:=hClass q hq ((le_max_left _ _).trans_lt hqC) hqZ
  refine ⟨hqP,?_⟩
  intro b
  by_cases hb:Odd b
  · obtain ⟨m,hm,hd,hM⟩:=hOdd a b hb
    exact ⟨m,hm,hd,hM.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left _ _)))⟩
  · have he:Even b:=Nat.not_odd_iff_even.mp hb
    have hqW:q.Coprime w:=hq.coprime_iff_not_dvd.mpr (fun hd=>by have hh:=Nat.le_of_dvd hw hd;omega)
    have hqSig:q.Coprime (sig w):=hq.coprime_iff_not_dvd.mpr (fun hd=>by have hh:=Nat.le_of_dvd (sig_pos hw) hd;omega)
    have hWN:(PowProd P a).Coprime (sig (q^b)):=by
      unfold PowProd
      apply Nat.Coprime.prod_left
      intro p hp
      exact (quiet_even (hP p hp) hq (fun h=>hqP (h ▸ hp)) (hMod p hp) he).pow_left _
    have hwp:0<w*q^b:=Nat.mul_pos hw (pow_pos hq.pos _)
    have hd:Den (w*q^b)=q^b*PowProd P a:=by
      have hDw:DenominatorProjection.D w=PowProd P a:=by rw [DenominatorProjection.D,←den_gcd hw];exact hDen
      have hDQ:DenominatorProjection.D (q^b)=q^b:=by rw [DenominatorProjection.D,←den_gcd (pow_pos hq.pos _)];exact OneCarrierDonor.den_prime_pow hq b
      change ((sig (w*q^b):ℚ)/((w*q^b:ℕ):ℚ)).den=q^b*PowProd P a
      rw [den_gcd hwp,←show DenominatorProjection.D (w*q^b)=(w*q^b)/(w*q^b).gcd (sig (w*q^b)) by rfl,
        DenominatorProjection.projection hw (pow_pos hq.pos _) (hqW.pow_left b).symm,hDw,hDQ,
        hWN.gcd_eq_one,(hqSig.pow_left b).gcd_eq_one,Nat.div_one,Nat.div_one,mul_comm]
    refine ⟨w*q^b,hwp,hd,?_⟩
    have hNP:0<PowProd P a:=pow_prod_pos hP a
    have hVP:0<PowProd P (fun p=>v p (b+1)):=pow_prod_pos hP _
    calc
      w*q^b≤max B w*q^b:=Nat.mul_le_mul_right _ (le_max_right _ _)
      _≤(q^b*PowProd P a)*max B w*PowProd P (fun p=>v p (b+1)):=by
        calc
          _ = q^b*max B w :=mul_comm _ _
          _≤q^b*PowProd P a*max B w:=Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hNP)
          _≤_:=Nat.le_mul_of_pos_right _ hVP
#print axioms quiet_even
#print axioms full_tower
end FullFreshPrimeTower
