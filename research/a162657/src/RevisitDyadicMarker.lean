import RevisitReciprocityMarker
import BinaryLayer
namespace RevisitDyadicMarker
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 12000000

/-- A cleared target t≥5 with a high binary layer in its own
row must have a used prime with exact order equal to that
layer. The existing neutral-coupon theorem supplies a
primitive donor not congruent to -1 modulo t; hence it
cannot be fresh at a maximum one-clear state. -/
theorem dyadic_marker {n M W p t L R j:ℕ} (hn:0<n)
    (h:Reach n M W) (ht:t.Prime) (ht5:5≤t) (hT:v t W=0)
    (hL:0<L) (hC:t.Coprime R) (hm:M=t^(L-1)*R)
    (hDiv:2^(j+2)∣L)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    ∃r:ℕ,r.Prime∧2^(j+2)∣r-1∧r∣M:=by
  obtain ⟨r,hr,hr4,hQuiet,hD,hOrd⟩:=BinaryLayer.layer_coupon ht ht5 j
  let _ : Fact r.Prime:=⟨hr⟩
  have hNz:(t:ZMod r)≠0:=by
    intro hz
    rw [hz,orderOf_zero] at hOrd
    exact (pow_pos (by decide:0<(2:ℕ)) _).ne' hOrd.symm
  have hOrdD:=ZMod.orderOf_dvd_card_sub_one hNz
  rw [hOrd] at hOrdD
  have hGeom:r∣G t L:=hD.trans (by obtain ⟨k,hk⟩:=hDiv;rw [hk];exact period_funding (dvd_refl _))
  have hSig:sig M=G t L*sig R:=by
    rw [hm,sigmul (hC.pow_left _),gpow ht,show L-1+1=L by omega]
  have hSigD:r∣sig M:=by rw [hSig];exact hGeom.trans (dvd_mul_right _ _)
  refine ⟨r,hr,hOrdD,?_⟩
  by_contra! hFresh
  have hEq:n*sig M=M*W:=(invariant hn h).2.2.1
  have hStock:r∣W:=(hr.dvd_mul.mp (hEq ▸ dvd_mul_of_dvd_right hSigD n)).resolve_left hFresh
  obtain ⟨_,_,_,hNext⟩:=RevisitFreshBarrier.fresh_barrier hn h ht hr hT hFresh hStock hMax
  exact hQuiet hNext

/-- The binary part of an even cleared row length is strictly
less than the cleared target whenever that prime is largest
in the witness. This is uniform in all exponents. -/
theorem largest_dyadic_bound {n M W p t L R e:ℕ} (hn:0<n)
    (h:Reach n M W) (ht:t.Prime) (ht5:5≤t) (hT:v t W=0)
    (hL:0<L) (hC:t.Coprime R) (hm:M=t^(L-1)*R)
    (hDiv:2^e∣L)
    (hLargest:∀r:ℕ,r.Prime → r∣M → r≤t)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    2^e<t:=by
  by_cases he:e<2
  · interval_cases e <;> omega
  · have hD:2^(e-2+2)∣L:=by rwa [show e-2+2=e by omega]
    obtain ⟨r,hr,hrD,hrM⟩:=dyadic_marker hn h ht ht5 hT hL hC hm hD hMax
    have hLe:=Nat.le_of_dvd (show 0<r-1 by have:=hr.two_le;omega) hrD
    rw [show e-2+2=e by omega] at hLe
    have hRt:=hLargest r hr hrM
    omega

/-- Combining odd-double and dyadic primitive markers gives a
quadratic upper bound for the ENTIRE even row length of a
largest cleared target t≡3 mod4, t≥5. -/
theorem largest_even_length_bound {n M W p t L R:ℕ} (hn:0<n)
    (h:Reach n M W) (ht:t.Prime) (ht5:5≤t) (ht4:t%4=3) (hT:v t W=0)
    (hL:0<L) (hR:0<R) (hC:t.Coprime R) (hm:M=t^(L-1)*R)
    (hEven:2∣L) (hLargest:∀r:ℕ,r.Prime → r∣M → r≤t)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    2*L<t^2:=by
  obtain ⟨e,d,he,hOdd,hEq,hOddBound⟩:=RevisitReciprocityMarker.largest_even_length_odd_part
    hn h ht ht4 hT hL hR hC hm hEven hLargest hMax
  have hD:2^e∣L:=by rw [hEq];exact dvd_mul_right _ _
  have hBin:=largest_dyadic_bound hn h ht ht5 hT hL hC hm hD hLargest hMax
  calc
    2*L=2^e*(2*d):=by rw [hEq];ring
    _<t*t:=Nat.mul_lt_mul_of_lt_of_le hBin hOddBound.le (by omega)
    _=t^2:=by ring

#print axioms dyadic_marker
#print axioms largest_dyadic_bound
#print axioms largest_even_length_bound
end RevisitDyadicMarker
