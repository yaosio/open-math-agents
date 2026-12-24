import RevisitSmallMultipliers
namespace RevisitBankCatalyst
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 12000000

/-- A temporary fresh row can fund a fixed integer-abundancy
bank, then be removed. The resulting stock multiplier is the
bank's index; no debt is retained at the catalyst prime. -/
theorem insert_bank {n M Z p F H K k:ℕ} (hn:0<n) (h:Reach n M Z)
    (hp:p.Prime) (hPM:p.Coprime M) (hPH:p.Coprime H) (hMH:M.Coprime H)
    (hPay:p∣Z) (hk:0<K)
    (hBank:RevisitCanonicalWalk.Walk true F H (F*K) k)
    (hFund:F∣(Z/p)*(p+1)):
    Reach n (M*H) (K*Z):=by
  have hM:0<M:=(invariant hn h).1
  have hZ:0<Z:=(invariant hn h).2.1
  have hH:0<H:=(RevisitPaidWalk.invariants (by
    have hD:F∣(Z/p)*(p+1):=hFund
    have hpZ:0<Z/p:=Nat.div_pos (Nat.le_of_dvd hZ hPay) hp.pos
    exact Nat.pos_of_dvd_of_pos hD (Nat.mul_pos hpZ (by omega)))
    (RevisitCanonicalWalk.to_paid (by
      have hpZ:0<Z/p:=Nat.div_pos (Nat.le_of_dvd hZ hPay) hp.pos
      exact Nat.pos_of_dvd_of_pos hFund (Nat.mul_pos hpZ (by omega))) hBank)).1
  let V:=(Z/p)*(p+1)
  have hOne:Reach n (M*p) V:=Reach.up h (RevisitPerfectCatalyst.fresh_edge hp hM hPM hPay)
  have hC:(M*p).Coprime H:=hMH.mul_left hPH
  have hAdded:=RevisitBankTransplant.multiply_stock hn hOne hBank hC hFund
  have hCP:p.Coprime (M*H):=hPM.mul_right hPH
  have hP':p∣K*Z:=hPay.trans (dvd_mul_left _ _)
  have hReverse:=RevisitPerfectCatalyst.fresh_edge hp (Nat.mul_pos hM hH) hCP hP'
  have hZform:Z/p*p=Z:=Nat.div_mul_cancel hPay
  have hDiv:(K*Z)/p=K*(Z/p):=by
    calc
      _=(K*(Z/p*p))/p:=congrArg (fun x=>K*x/p) hZform.symm
      _=_:=by rw [←mul_assoc,Nat.mul_div_cancel _ hp.pos]
  have hEq:((K*Z)/p)*(p+1)=V*K:=by rw [hDiv];unfold V;ring
  rw [hEq] at hReverse
  have hForm:M*p*H=M*H*p:=by ring
  rw [hForm] at hAdded
  exact Reach.down hAdded hReverse

/-- Every target having a prime factor larger than five can
reach the triperfect seed 120 with three times its initial
stock, from one temporary odd-prime purchase. -/
theorem triple_seed {n p:ℕ} (hn:0<n) (hp:p.Prime) (hp5:5<p) (hD:p∣n):
    Reach n 120 (3*n):=by
  have hp2:p≠2:=by omega
  have hpOdd:=hp.odd_of_ne_two hp2
  have hC:p.Coprime 120:=by
    rw [show (120:ℕ)=2^3*3*5 by decide]
    exact ((((Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).pow_right _).mul_right
      ((Nat.coprime_primes hp (by decide:(3:ℕ).Prime)).mpr (by omega))).mul_right
       ((Nat.coprime_primes hp (by decide:(5:ℕ).Prime)).mpr (by omega))
  have hEven:2∣p+1:=by have hh:=Nat.odd_iff.mp hpOdd;omega
  have hFund:2∣(n/p)*(p+1):=dvd_mul_of_dvd_right hEven _
  have h:=insert_bank hn (Reach.start (n:=n)) hp (by simp) hC (by simp) hD
    (by decide:0<(3:ℕ)) (show RevisitCanonicalWalk.Walk true 2 120 (2*3) 4 from RevisitSmallMultipliers.bank3) hFund
  simpa using h

#print axioms insert_bank
#print axioms triple_seed
end RevisitBankCatalyst
