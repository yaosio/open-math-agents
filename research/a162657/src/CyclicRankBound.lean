import CyclicBlockWalk
import FinitePoweredPath
namespace CyclicRankBound
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicBlockWalk FinitePoweredPath
set_option maxHeartbeats 10000000

def idx (r:ℕ):ℕ:=(r-3)/2

theorem base_idx {r:ℕ} (hr:r.Prime) (hr2:r≠2):base (idx r)=r:=by
  rcases hr.eq_two_or_odd with h|h
  · contradiction
  · have hTwo:=hr.two_le
    unfold base idx
    omega

theorem odd_image_ledger {R:ℕ} (hR:0<R):
    ∃ S:Finset ℕ,S.card≤R.primeFactors.card∧
      ((sig R:ℚ)/R≤2*∏ k∈S,row (base k) (R.factorization (base k))) := by
  classical
  let P:=R.primeFactors.erase 2
  let S:=P.image idx
  have hBase (r:ℕ) (hr:r∈P):base (idx r)=r:=base_idx (Nat.mem_primeFactors.mp (mem_erase.mp hr).2).1 (mem_erase.mp hr).1
  have hInj:Set.InjOn idx (↑P:Set ℕ):=by
    intro r hr s hs h
    have h1:=hBase r hr
    have h2:=hBase s hs
    rw [h] at h1
    exact h1.symm.trans h2
  have hProd:(∏ k∈S,row (base k) (R.factorization (base k)))=∏r∈P,row r (R.factorization r):=by
    unfold S
    rw [prod_image hInj]
    apply prod_congr rfl
    intro r hr
    rw [hBase r hr]
  refine ⟨S,card_image_le.trans (card_le_card (erase_subset _ _)),?_⟩
  rw [ratio_rows hR,hProd]
  have hNonneg:0≤∏r∈P,row r (R.factorization r):=prod_nonneg fun r hr=>(row_bounds (Nat.mem_primeFactors.mp (mem_erase.mp hr).2).1.two_le).1
  by_cases h2:2∈R.primeFactors
  · have hSet:insert 2 P=R.primeFactors:=insert_erase h2
    rw [←hSet,prod_insert (notMem_erase _ _)]
    have hb:row 2 (R.factorization 2)≤2:=by
      have hh:=(row_bounds (p:=2) (e:=R.factorization 2) (by decide)).2
      norm_num at hh;exact hh
    exact mul_le_mul_of_nonneg_right hb hNonneg
  · have hSet:P=R.primeFactors:=erase_eq_of_notMem h2
    rw [hSet] at hNonneg ⊢
    linarith

def residualCap (F K:ℕ):ℕ:=4*(4*K^2+1)*F^2

def rankCap (F K:ℕ):ℕ:=K^2*(residualCap F K+1)

/-- Absolute residual AND total rank bounds for an arbitrary sequence
of disjoint jointly paid blocks of bounded individual rank K. The
number of blocks and their prime bases/exponents are not assumed bounded. -/
theorem bounds {F K R Z N:ℕ} (hF:0<F) (hK:0<K) (hP:CyclicBlockWalk.Walk F K R Z N):
    Z≤residualCap F K∧R.primeFactors.card≤rankCap F K∧N≤K*(residualCap F K+1) := by
  obtain ⟨hR,hZ,hFN,hLedger,hRank,A,hAR,hAN,hA⟩:=CyclicBlockWalk.invariant hF hK hP
  have hRanks:=CyclicBlockWalk.rank_by_residual hF hK hP
  obtain ⟨S,hCard,hRow⟩:=odd_image_ledger hR
  have hRat:(Z:ℚ)=(F:ℚ)*((sig R:ℚ)/R):=by
    rw [←mul_div_assoc]
    apply (eq_div_iff (by positivity : (R:ℚ)≠0)).2
    exact_mod_cast hLedger.symm
  have hL:(Z:ℚ)≤2*(F:ℚ)*∏k∈S,row (base k) (R.factorization (base k)):=by
    rw [hRat]
    have hh:=mul_le_mul_of_nonneg_left hRow (by positivity :0≤(F:ℚ))
    calc
      _≤(F:ℚ)*(2*∏k∈S,row (base k) (R.factorization (base k))) := hh
      _=_:=by ring
  have hW:∀k∈S,0≤row (base k) (R.factorization (base k))∧
      row (base k) (R.factorization (base k))≤(2*(k:ℚ)+3)/(2*(k:ℚ)+2):=by
    intro k hk
    have hb:=row_bounds (p:=base k) (e:=R.factorization (base k)) (by unfold base;omega)
    refine ⟨hb.1,?_⟩
    convert hb.2 using 1
    unfold base
    push_cast
    ring_nf
  have hBound:Z≤residualCap F K:=BoundedBlockBudget.final_bound hZ (hCard.trans hRanks.2) _ hW hL
  exact ⟨hBound,hRanks.2.trans (Nat.mul_le_mul_left _ (by omega)),hRanks.1.trans (Nat.mul_le_mul_left _ (by omega))⟩

#print axioms odd_image_ledger
#print axioms bounds
end CyclicRankBound
