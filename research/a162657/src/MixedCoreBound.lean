import CriticalSquarefreePaths
namespace MixedCoreBound
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open ThresholdDeletion DenominatorDeletion CriticalSquarefreePaths
open scoped BigOperators
set_option maxHeartbeats 12000000
set_option linter.unnecessarySeqFocus false

/-- Given the target and genuinely powered rows, no squarefree helper
can exceed the largest prime in their divisor sums (or 3). This
requires no minimality assumption and no direct funding assumption. -/
theorem core_max {Q T:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (a t:ℕ→ℕ) (ha:∀p∈Q,0<a p) (hD:Den (PowProd Q a)=PowProd T t)
    {B:ℕ} (hB:3≤B) (hCore:∀p∈Q,terminal T a p→p≤B ∧
      ∀ r, r.Prime → (r ∣ G p (a p+1)) → r ≤ B):∀p∈Q,p≤B:=by
  classical
  intro p hp
  let R:=Q.max' ⟨p,hp⟩
  have hR:R∈Q:=max'_mem _ _
  have hMax:∀q∈Q,q≤R:=fun q hq=>le_max' _ _ hq
  by_contra! hPB
  have hRB:B<R:=hPB.trans_le (hMax p hp)
  have hRT:¬terminal T a R:=fun h=>not_lt_of_ge (hCore R hR h).1 hRB
  have hRa:a R=1:=by have hh:=ha R hR;have hn:¬1<a R:=fun h=>hRT (Or.inr h);omega
  have hRnot:R∉T:=fun h=>hRT (Or.inl h)
  have hTP:PrimeSet T:=fun q hq=>hQ q (hT hq)
  have hVal:=valuation hQ a R
  rw [hD,powprod_v hTP] at hVal
  simp [hR,hRnot,hRa] at hVal
  have hL:0<loss (weight a) Q R:=by omega
  have hExists:∃s∈Q,0<weight a s R:=by
    by_contra! hn
    have hZero:loss (weight a) Q R=0:=by unfold loss;exact sum_eq_zero (fun s hs=>by have hh:=hn s hs;omega)
    omega
  obtain ⟨s,hs,hw⟩:=hExists
  have hSig:R∣G s (a s+1):=((hQ R hR).dvd_iff_one_le_factorization (Gpos s _ (Nat.succ_pos _)).ne').mpr hw
  by_cases hST:terminal T a s
  · exact not_lt_of_ge ((hCore s hs hST).2 R (hQ R hR) hSig) hRB
  · have hSa:a s=1:=by have hh:=ha s hs;have hn:¬1<a s:=fun h=>hST (Or.inr h);omega
    rw [hSa,show G s (1+1)=s+1 by simp [G,Finset.sum_range_succ,add_comm]] at hSig
    have hS2:s≠2:=fun h=>by have hh:=Nat.le_of_dvd (by decide :0<3) (show R∣3 by simpa [h] using hSig);omega
    have hSodd:=Nat.odd_iff.mp ((hQ s hs).odd_of_ne_two hS2)
    have hRodd:=Nat.odd_iff.mp ((hQ R hR).odd_of_ne_two (by omega))
    obtain ⟨k,hk⟩:=hSig
    have hk2:2≤k:=by
      by_contra! h
      have hk0:k=0∨k=1:=by omega
      rcases hk0 with rfl|rfl <;> simp at hk <;> omega
    have hge:=Nat.mul_le_mul_left R hk2
    rw [←hk] at hge
    have hSR:=hMax s hs
    omega

/-- An explicit bound requiring only the core divisor sums and core
primes, without factoring all the core divisor sums. -/
theorem row_bound {Q T:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (a t:ℕ→ℕ) (ha:∀p∈Q,0<a p) (hD:Den (PowProd Q a)=PowProd T t)
    {B:ℕ} (hB:3≤B) (hCore:∀p∈Q,terminal T a p→p≤B ∧ G p (a p+1)≤B):∀p∈Q,p≤B:=
  core_max hQ hT a t ha hD hB (fun p hp hT=>⟨(hCore p hp hT).1,fun _r _hr hd=>(Nat.le_of_dvd (Gpos p _ (Nat.succ_pos _)) hd).trans (hCore p hp hT).2⟩)
#print axioms core_max
#print axioms row_bound
end MixedCoreBound
