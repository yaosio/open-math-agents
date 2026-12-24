import RevisitMinimalFailureCore
namespace RevisitFreshSize
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 9000000

/-- At a maximal one-defect state with cleared prime t≥5,
every fresh residual prime is at least 2t−1. In particular
the binary row cannot be fresh when even stock remains. -/
theorem fresh_lower {n M W p t u:ℕ} (hn:0<n) (h:Reach n M W)
    (ht:t.Prime) (ht5:5≤t) (hu:u.Prime) (hT:v t W=0)
    (hFresh:¬u∣M) (hStock:u∣W)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    2*t-1≤u:=by
  obtain ⟨_,_,_,hD⟩:=RevisitFreshBarrier.fresh_barrier hn h ht hu hT hFresh hStock hMax
  obtain ⟨k,hk⟩:=hD
  have hk0:0<k:=by
    by_contra! h
    have he:k=0:=by omega
    rw [he,mul_zero] at hk
    omega
  have hk2:2≤k:=by
    by_contra! h
    have he:k=1:=by omega
    rw [he,mul_one] at hk
    have hEven:2∣u:=by
      have hOdd:=Nat.odd_iff.mp (ht.odd_of_ne_two (by omega:t≠2))
      omega
    have hu2:u=2:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two hu).mp hEven |>.symm
    omega
  have hh:2*t≤u+1:=by rw [hk,mul_comm];exact Nat.mul_le_mul_left _ hk2
  omega

/-- In the same state, an odd witness forces odd residual
stock. For odd target n this in turn forces odd sigma(m). -/
theorem odd_core {n M W p t:ℕ} (hn:0<n) (h:Reach n M W)
    (ht:t.Prime) (ht5:5≤t) (hT:v t W=0) (hOdd:Odd M) (hnOdd:Odd n)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    Odd W∧Odd (sig M):=by
  have hNo:¬2∣M:=by
    have hh:=Nat.odd_iff.mp hOdd
    omega
  have hNoW:¬2∣W:=by
    intro hD
    have hh:=fresh_lower hn h ht ht5 Nat.prime_two hT hNo hD hMax
    omega
  have hWO:Odd W:=Nat.odd_iff.mpr (by omega)
  have hEq:=(invariant hn h).2.2.1
  have hSig:Odd (sig M):=by
    by_contra! hh
    have hEven:2∣sig M:=even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hh)
    have hD:2∣n*sig M:=dvd_mul_of_dvd_right hEven _
    rw [hEq] at hD
    rcases Nat.prime_two.dvd_mul.mp hD with hM|hW
    · exact hNo hM
    · exact hNoW hW
  exact ⟨hWO,hSig⟩

/-- An odd maximum one-defect witness, with cleared prime at
least five, is necessarily a perfect square. -/
theorem square_core {n M W p t:ℕ} (hn:0<n) (h:Reach n M W)
    (ht:t.Prime) (ht5:5≤t) (hT:v t W=0) (hOdd:Odd M) (hnOdd:Odd n)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    ∃K:ℕ,M=K^2:=by
  classical
  have hSig:Odd (sig M):=(odd_core hn h ht ht5 hT hOdd hnOdd hMax).2
  have hM:0<M:=(invariant hn h).1
  let P:=M.primeFactors
  have hP:PrimeSet P:=fun r hr=>(Nat.mem_primeFactors.mp hr).1
  let e (r:ℕ):ℕ:=v r M
  have hForm:M=PowProd P e:=Nat.prod_primeFactors_pow_factorization hM.ne'
  have hSigForm:sig M=∏r∈P,G r (e r+1):=by rw [←sigma_product hP,←hForm]
  have hEven:∀r∈P,Even (e r):=by
    intro r hr
    by_contra! hh
    have hOddE:=Nat.not_even_iff_odd.mp hh
    have hRodd:Odd r:=by
      apply (hP r hr).odd_of_ne_two
      intro he
      subst r
      have hD:2∣M:=(Nat.mem_primeFactors.mp hr).2.1
      have hO:=Nat.odd_iff.mp hOdd
      omega
    have hDiv:2∣G r (e r+1):=(DyadicCarryCore.gate hRodd _).mpr (by have hh:=Nat.odd_iff.mp hOddE;omega)
    have hD:2∣sig M:=by rw [hSigForm];exact hDiv.trans (Finset.dvd_prod_of_mem (fun q=>G q (e q+1)) hr)
    have hh:=Nat.odd_iff.mp hSig
    omega
  let K:=PowProd P (fun r=>e r/2)
  refine ⟨K,?_⟩
  rw [hForm]
  unfold K PowProd
  rw [←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro r hr
  rw [←pow_mul]
  have hh:=hEven r hr
  obtain ⟨k,hk⟩:=hh
  congr 1
  change e r=e r/2*2
  rw [hk]
  omega

#print axioms fresh_lower
#print axioms odd_core
#print axioms square_core
end RevisitFreshSize
