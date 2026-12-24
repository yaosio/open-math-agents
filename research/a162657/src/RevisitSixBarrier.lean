import RevisitPerfectCatalyst
namespace RevisitSixBarrier
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 9000000

/-- A maximum one-defect core avoiding both 2 and 3 has no
fresh stock at all. A fresh prime would catalyze insertion
of the perfect block 6, preserving the cleared odd target
and strictly increasing Z. Consequently the support is
closed under the divisor sum. -/
theorem closed_if_no_six {n M W p t:ℕ} (hn:0<n) (h:Reach n M W)
    (ht:t.Prime) (ht5:5≤t) (hT:v t W=0) (hC:M.Coprime 6)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    (∀ r : ℕ, r.Prime → r∣W → r∣M) ∧ (∀ r : ℕ, r.Prime → r∣sig M → r∣M):=by
  have hW:0<W:=(invariant hn h).2.1
  have h2C:(2:ℕ).Coprime M:=(hC.of_dvd_right (by decide:2∣(6:ℕ))).symm
  have h3C:(3:ℕ).Coprime M:=(hC.of_dvd_right (by decide:3∣(6:ℕ))).symm
  have hStock:∀ r : ℕ, r.Prime → r∣W → r∣M:=by
    intro r hr hD
    by_contra! hFresh
    have hLower:=RevisitFreshSize.fresh_lower hn h ht ht5 hr hT hFresh hD hMax
    have hr2:r≠2:=by omega
    have hr3:r≠3:=by omega
    have hRC:r.Coprime M:=(hr.coprime_iff_not_dvd).mpr hFresh
    have hNew:=RevisitPerfectCatalyst.insert_six hn h hr hr2 hr3 hRC h2C h3C hD
    have hz:v t 2=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have hZero:v t (2*W)=0:=by rw [v_mul (by decide:(0:ℕ)<2) hW,hz,hT,zero_add]
    have hBound:=hMax _ _ hNew (Or.inr hZero)
    omega
  refine ⟨hStock,?_⟩
  intro r hr hD
  by_contra! hFresh
  have hEq:=(invariant hn h).2.2.1
  have hh:r∣n*sig M:=dvd_mul_of_dvd_right hD _
  rw [hEq] at hh
  have hDW: r∣W:=(hr.dvd_mul.mp hh).resolve_left hFresh
  exact hFresh (hStock r hr hDW)

/-- If the maximum one-defect core is coprime to six and n is
odd, it is an odd square with sigma-closed support. -/
theorem closed_square_if_no_six {n M W p t:ℕ} (hn:0<n) (h:Reach n M W)
    (ht:t.Prime) (ht5:5≤t) (hT:v t W=0) (hC:M.Coprime 6) (hnOdd:Odd n)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    (∃K:ℕ,M=K^2)∧(∀ r : ℕ, r.Prime → r∣sig M → r∣M):=by
  have h2C:(2:ℕ).Coprime M:=(hC.of_dvd_right (by decide:2∣(6:ℕ))).symm
  have hNo:¬2∣M:=(Nat.prime_two.coprime_iff_not_dvd).mp h2C
  have hOdd:Odd M:=Nat.odd_iff.mpr (by omega)
  exact ⟨RevisitFreshSize.square_core hn h ht ht5 hT hOdd hnOdd hMax,
    (closed_if_no_six hn h ht ht5 hT hC hMax).2⟩

#print axioms closed_if_no_six
#print axioms closed_square_if_no_six
end RevisitSixBarrier
