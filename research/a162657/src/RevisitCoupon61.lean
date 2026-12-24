import RevisitGlobalTwoCoupons
import Mathlib.Tactic.NormNum.Prime
namespace RevisitCoupon61
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000

theorem binary_G (L:ℕ):G 2 L=2^L-1:=by
  have h:=G_sub_one 2 L (by decide:1≤2)
  simpa using h

theorem value_one {p n:ℕ} (hp:p.Prime) (hn:0<n) (h:p∣n) (h2:¬p^2∣n):v p n=1:=by
  have h1:1≤v p n:=(hp.dvd_iff_one_le_factorization hn.ne').mp h
  have hh:¬2≤v p n:=fun hv=>h2 ((hp.pow_dvd_iff_le_factorization hn.ne').mpr hv)
  omega

theorem value_lower {p n k:ℕ} (hp:p.Prime) (hn:0<n) (h:p^k∣n):k≤v p n:=
  (hp.pow_dvd_iff_le_factorization hn.ne').mp h

theorem coupon_one: RevisitPricedCoupon.Coupon 61 1 19 21 (13^2*337):=by
  have hSig:sig (13^2*337)=61854:=by
    rw [sigmul (by decide),gpow (by norm_num:Nat.Prime 13),sigprime (by norm_num:Nat.Prime 337)] <;> decide
  have h61:(61:ℕ).Prime:=by decide
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩
  · intro s hs hd
    rcases hs.dvd_mul.mp hd with h|h
    · have h':s=13:=(Nat.prime_dvd_prime_iff_eq hs (by norm_num:Nat.Prime 13)).mp (hs.dvd_of_dvd_pow h)
      rw [h'];decide
    · have h':s=337:=(Nat.prime_dvd_prime_iff_eq hs (by norm_num:Nat.Prime 337)).mp h
      rw [h'];decide
  · rw [hSig,binary_G];decide
  · rw [hSig]
    have h:=value_lower Nat.prime_two (by decide:0<61854) (by decide:2^1∣61854)
    omega
  · rw [hSig, value_one h61 (by decide:0<61854) (by decide) (by decide),binary_G,
      show v 61 (2^21-1)=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)] <;> decide

theorem coupon_two: RevisitPricedCoupon.Coupon 61 2 44 47 (37*4513):=by
  have hSig:sig (37*4513)=171532:=by
    rw [sigmul (by decide),sigprime (by norm_num:Nat.Prime 37),sigprime (by norm_num:Nat.Prime 4513)] <;> decide
  have h61:(61:ℕ).Prime:=by decide
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩
  · intro s hs hd
    rcases hs.dvd_mul.mp hd with h|h
    · have h':s=37:=(Nat.prime_dvd_prime_iff_eq hs (by norm_num:Nat.Prime 37)).mp h
      rw [h'];decide
    · have h':s=4513:=(Nat.prime_dvd_prime_iff_eq hs (by norm_num:Nat.Prime 4513)).mp h
      rw [h'];decide
  · rw [hSig,binary_G];decide
  · rw [hSig]
    have h:=value_lower Nat.prime_two (by decide:0<171532) (by decide:2^2∣171532)
    omega
  · rw [hSig,value_one h61 (by decide:0<171532) (by decide) (by decide),binary_G,
      show v 61 (2^47-1)=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)] <;> decide

/-- Explicit uniform exponent threshold 46 for every q>61.
In particular the powered coupon structure in the finite tests
generalizes to all larger primes, not merely (61,131). -/
theorem threshold_61:∀q:ℕ,q.Prime→61<q→∀a b:ℕ,0<a→0<b→61∣G q (b+1)→46≤v 61 (b+1)→
    ∃m:ℕ,0<m∧Den m=61^a*q^b:=by
  apply RevisitPricedCoupon.paired_coupon_uniform (I₁:=1) (E₁:=19) (L₁:=21) (H₁:=13^2*337)
    (I₂:=2) (E₂:=44) (L₂:=47) (H₂:=37*4513) (by decide) (by decide) coupon_one coupon_two
  have hS1:sig (13^2*337)=61854:=by
    rw [sigmul (by decide),gpow (by norm_num:Nat.Prime 13),sigprime (by norm_num:Nat.Prime 337)] <;> decide
  have hS2:sig (37*4513)=171532:=by
    rw [sigmul (by decide),sigprime (by norm_num:Nat.Prime 37),sigprime (by norm_num:Nat.Prime 4513)] <;> decide
  rw [hS1,hS2,binary_G,binary_G,
    show Nat.gcd ((2^21-1)*61854) ((2^47-1)*171532)=2*61 by decide]
  intro q hq h
  rcases hq.dvd_mul.mp h with h|h
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
    omega
  · have he:q=61:=(Nat.prime_dvd_prime_iff_eq hq (by norm_num:Nat.Prime 61)).mp h
    omega

#print axioms threshold_61
end RevisitCoupon61
