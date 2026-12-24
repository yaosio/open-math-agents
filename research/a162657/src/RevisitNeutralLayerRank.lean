import RevisitClosedPrimitiveBound
import CompositeNeutralReserve
namespace RevisitNeutralLayerRank
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 12000000

/-- Any neutral primitive divisor of the cleared target's
current row must already be used at a maximum one-clear
state, even if other fresh primes exist. -/
theorem neutral_used {n M W p t L R r d:ℕ}
    (hn:0<n) (h:Reach n M W) (ht:t.Prime) (hT:v t W=0)
    (hr:r.Prime) (hd:1<d) (hOrd:orderOf (t:ZMod r)=d) (hDiv:d∣L)
    (hL:0<L) (hC:t.Coprime R) (hm:M=t^(L-1)*R)
    (hQuiet:¬t∣r+1)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    r∣M:=by
  have hGeom:r∣G t L:=CompositePrimitiveSupply.prime_dvd_geometric_sum_of_exact_order hd hr hOrd hDiv
  have hSig:sig M=G t L*sig R:=by rw [hm,sigmul (hC.pow_left _),gpow ht,show L-1+1=L by omega]
  have hD:r∣sig M:=by rw [hSig];exact hGeom.trans (dvd_mul_right _ _)
  by_contra! hFresh
  have hEq:n*sig M=M*W:=(invariant hn h).2.2.1
  have hStock:r∣W:=(hr.dvd_mul.mp (hEq ▸ dvd_mul_of_dvd_right hD n)).resolve_left hFresh
  obtain ⟨_,_,_,hNext⟩:=RevisitFreshBarrier.fresh_barrier hn h ht hr hT hFresh hStock hMax
  exact hQuiet hNext

/-- Every distinct dyadic layer ≥4, and for t≡3 mod4 each
doubled odd divisor >2, forces a distinct used prime. Hence
their count is bounded by the support rank minus the target
itself. Holds without a largest-prime hypothesis. -/
theorem neutral_layer_rank {n M W p t L R:ℕ}
    (hn:0<n) (h:Reach n M W) (ht:t.Prime) (ht5:5≤t) (hT:v t W=0)
    (hL:0<L) (hC:t.Coprime R) (hm:M=t^(L-1)*R)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W)
    (I:Finset ℕ) (hI:∀d∈I,d∣L∧
      ((∃j:ℕ,d=2^(j+2))∨(∃k:ℕ,1<k∧Odd k∧d=2*k∧t%4=3))):
    I.card≤(M.primeFactors.erase t).card:=by
  classical
  have ex(d:ℕ)(hd:d∈I):∃r:ℕ,r.Prime∧r≠t∧orderOf (t:ZMod r)=d∧¬t∣r+1:=by
    rcases (hI d hd).2 with ⟨j,rfl⟩|⟨k,hk,hOdd,rfl,ht4⟩
    · obtain ⟨r,hr,_,hQuiet,_,hO⟩:=BinaryLayer.layer_coupon ht ht5 j
      have hrne:r≠t:=by
        intro he
        subst r
        let _ : Fact t.Prime:=⟨ht⟩
        rw [ZMod.natCast_self,orderOf_zero] at hO
        exact (pow_pos (by decide:0<(2:ℕ)) _).ne' hO.symm
      exact ⟨r,hr,hrne,hO,hQuiet⟩
    · obtain ⟨r,hr,hr2,hrNe,hO⟩:=CompositeNeutralReserve.negative_order (q:=t) (by omega) hk hOdd
      exact ⟨r,hr,hrNe,hO,TernaryNeutralSupply.neutral_of_order_twice_odd ht hr ht4 hr2 hrNe.symm hOdd hO⟩
  let f(d:ℕ):ℕ:=if hd:d∈I then Classical.choose (ex d hd) else 0
  have hf(d:ℕ)(hd:d∈I):(f d).Prime∧f d≠t∧orderOf (t:ZMod (f d))=d∧¬t∣f d+1:=by
    unfold f
    rw [dif_pos hd]
    exact Classical.choose_spec (ex d hd)
  have hInj:Set.InjOn f ↑I:=by
    intro i hi j hj he
    have hiO:orderOf (t:ZMod (f i))=i:=(hf i hi).2.2.1
    have hjO:orderOf (t:ZMod (f j))=j:=(hf j hj).2.2.1
    rw [he] at hiO
    exact hiO.symm.trans hjO
  have hM:0<M:=(invariant hn h).1
  have hSub:I.image f⊆M.primeFactors.erase t:=by
    intro r hr
    obtain ⟨d,hd,rfl⟩:=mem_image.mp hr
    obtain ⟨hr,hrNe,hOrd,hQuiet⟩:=hf d hd
    have hd1:1<d:=by
      rcases (hI d hd).2 with ⟨j,rfl⟩|⟨k,hk,_,rfl,_⟩
      · have hh:2^2≤2^(j+2):=Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · omega
    have hUsed:=neutral_used hn h ht hT hr hd1 hOrd (hI d hd).1 hL hC hm hQuiet hMax
    exact mem_erase.mpr ⟨hrNe,Nat.mem_primeFactors.mpr ⟨hr,hUsed,hM.ne'⟩⟩
  rw [←card_image_of_injOn hInj]
  exact card_le_card hSub

#print axioms neutral_used
#print axioms neutral_layer_rank
end RevisitNeutralLayerRank
