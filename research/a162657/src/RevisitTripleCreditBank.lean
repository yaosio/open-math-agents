import RevisitBankTransplant
namespace RevisitTripleCreditBank
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 9000000

/-- A triperfect, 3-free bank can be built from just 32 units
of paid stock. Revisit the binary row rather than funding
its full 2^8 at the outset. -/
theorem bank32:RevisitCanonicalWalk.Walk true 32 459818240 96 9:=by
  let h0:RevisitCanonicalWalk.Walk true 32 1 32 0:=RevisitCanonicalWalk.Walk.start
  have h1:RevisitCanonicalWalk.Walk true 32 2 48 1:=
    RevisitCanonicalWalk.Walk.step (p:=2) (e:=0) (d:=1) (R:=1) h0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2:RevisitCanonicalWalk.Walk true 32 4 56 2:=
    RevisitCanonicalWalk.Walk.step (p:=2) (e:=1) (d:=1) (R:=1) h1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3:RevisitCanonicalWalk.Walk true 32 28 64 3:=
    RevisitCanonicalWalk.Walk.step (p:=7) (e:=0) (d:=1) (R:=4) h2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4:RevisitCanonicalWalk.Walk true 32 224 72 4:=
    RevisitCanonicalWalk.Walk.step (p:=2) (e:=2) (d:=3) (R:=7) h3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5:RevisitCanonicalWalk.Walk true 32 1792 73 5:=
    RevisitCanonicalWalk.Walk.step (p:=2) (e:=5) (d:=3) (R:=7) h4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6:RevisitCanonicalWalk.Walk true 32 130816 74 6:=
    RevisitCanonicalWalk.Walk.step (p:=73) (e:=0) (d:=1) (R:=1792) h5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7:RevisitCanonicalWalk.Walk true 32 4840192 76 7:=
    RevisitCanonicalWalk.Walk.step (p:=37) (e:=0) (d:=1) (R:=130816) h6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8:RevisitCanonicalWalk.Walk true 32 91963648 80 8:=
    RevisitCanonicalWalk.Walk.step (p:=19) (e:=0) (d:=1) (R:=4840192) h7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact RevisitCanonicalWalk.Walk.step (p:=5) (e:=0) (d:=1) (R:=91963648) h8
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem three_credit {n M Z:ℕ} (hn:0<n) (h:Reach n M Z)
    (hC:M.Coprime 459818240) (hPay:32∣Z):
    Reach n (M*459818240) (Z*3):=
  RevisitBankTransplant.multiply_stock hn h (show RevisitCanonicalWalk.Walk true 32 459818240 (32*3) 9 from bank32) hC hPay

/-- At a maximum one-defect state with cleared prime not 3,
a coprime bank made from just 32 units of stock cannot be
available: it would triple stock without restoring t. -/
theorem bank32_barrier {n M Z p t:ℕ} (hn:0<n) (h:Reach n M Z)
    (ht:t.Prime) (hne:t≠3) (hT:v t Z=0)
    (hMax:∀m W:ℕ,Reach n m W→OneClear p t W→W≤Z):
    ¬(M.Coprime 459818240∧32∣Z):=by
  rintro ⟨hC,hPay⟩
  have hNew:=three_credit hn h hC hPay
  have hZ:0<Z:=(invariant hn h).2.1
  have h3:v t 3=0:=Nat.factorization_eq_zero_of_not_dvd (by
    intro h;exact hne ((Nat.prime_dvd_prime_iff_eq ht (by decide:(3:ℕ).Prime)).mp h))
  have hZero:v t (Z*3)=0:=by rw [v_mul hZ (by decide:0<(3:ℕ)),hT,h3,add_zero]
  have hBound:=hMax _ _ hNew (Or.inr hZero)
  omega

#print axioms bank32
#print axioms three_credit
#print axioms bank32_barrier
end RevisitTripleCreditBank
