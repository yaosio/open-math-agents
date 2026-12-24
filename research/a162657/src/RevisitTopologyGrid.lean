import RevisitTargetwardCoalitions
import RevisitNeutralPeriod
namespace RevisitTopologyGrid
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid DenominatorDeletion ThresholdDeletion
set_option maxHeartbeats 12000000

/-- Every finite powered witness generates an independent
infinite grid through its original target exponents while
keeping *every* within-support valuation credit exactly
unchanged. In particular the weighted funding digraph,
the SCC decomposition, serial direction and all auxiliary
exponents remain unchanged. No fresh-prime existence
assumption or positive initial shift is necessary. -/
theorem protected_topology_grid {Q T S:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q) (hS:PrimeSet S) (hQS:Q⊆S)
    (a t:ℕ→ℕ) (ht:∀p∈T,0<t p) (hD:Den (PowProd Q a)=PowProd T t):
    ∃P:ℕ→ℕ,(∀r∈T,0<P r)∧
      ∀k:ℕ→ℕ,
        let b:=fun r=>a r+(if r∈T then P r*k r else 0)
        (∀r∈Q,∀s∈S,weight b r s=weight a r s)∧
        Den (PowProd Q b)=PowProd T (fun r=>t r+P r*k r):=by
  classical
  have ex(r:ℕ):∃P:ℕ,r∈T→0<P∧∀d:ℕ,P∣d→∀s∈S,s≠r→
      v s (G r (a r+d+1))=v s (G r (a r+1)):=by
    by_cases hr:r∈T
    · obtain ⟨L,hL,hPer⟩:=RevisitNeutralPeriod.protected_period (hQ r (hT hr)) (by omega:0<a r+1) (S.erase r)
        (fun s hs=>⟨hS s (mem_erase.mp hs).2,(mem_erase.mp hs).1⟩)
      refine ⟨L,fun _=>⟨hL,?_⟩⟩
      intro d hd s hs hne
      simpa [add_assoc,add_comm d 1] using hPer d hd s (mem_erase.mpr ⟨hne,hs⟩)
    · exact ⟨1,fun h=>(hr h).elim⟩
  choose P hP using ex
  refine ⟨P,fun r hr=>(hP r hr).1,?_⟩
  intro k
  let b:=fun r=>a r+(if r∈T then P r*k r else 0)
  have hW:∀r∈Q,∀s∈S,weight b r s=weight a r s:=by
    intro r hr s hs
    by_cases hRT:r∈T
    · by_cases hsr:s=r
      · subst s
        have h0:v r (G r (b r+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd (hQ r hr).one_lt (by omega))
        have h1:v r (G r (a r+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd (hQ r hr).one_lt (by omega))
        exact h0.trans h1.symm
      · unfold weight b
        rw [if_pos hRT]
        exact (hP r hRT).2 _ (dvd_mul_right _ _) s hs hsr
    · unfold weight b
      rw [if_neg hRT,add_zero]
  refine ⟨hW,?_⟩
  have hTP:PrimeSet T:=fun r hr=>hQ r (hT hr)
  apply Nat.eq_of_factorization_eq (den_pos (pow_prod_pos hQ b)).ne' (pow_prod_pos hTP _).ne'
  intro r
  change v r (Den (PowProd Q b))=v r (PowProd T (fun r=>t r+P r*k r))
  rw [valuation hQ b r,powprod_v hTP]
  by_cases hrQ:r∈Q
  · have hLoss:loss (weight b) Q r=loss (weight a) Q r:=sum_congr rfl (fun p hp=>hW p hp r (hQS hrQ))
    rw [hLoss,if_pos hrQ]
    have hOld:=valuation hQ a r
    rw [hD,powprod_v hTP,if_pos hrQ] at hOld
    by_cases hrT:r∈T
    · rw [if_pos hrT] at hOld ⊢
      have hpos:=ht r hrT
      unfold b
      rw [if_pos hrT]
      omega
    · rw [if_neg hrT] at hOld ⊢
      unfold b
      rw [if_neg hrT,add_zero]
      exact hOld.symm
  · have hrT:r∉T:=fun h=>hrQ (hT h)
    simp [hrQ,hrT]

theorem topology_grid {Q T:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (a t:ℕ→ℕ) (ht:∀p∈T,0<t p) (hD:Den (PowProd Q a)=PowProd T t):
    ∃P:ℕ→ℕ,(∀r∈T,0<P r)∧
      ∀k:ℕ→ℕ,
        let b:=fun r=>a r+(if r∈T then P r*k r else 0)
        (∀r∈Q,∀s∈Q,weight b r s=weight a r s)∧
        Den (PowProd Q b)=PowProd T (fun r=>t r+P r*k r):=by
  exact protected_topology_grid hQ hT hQ (subset_rfl) a t ht hD

/-- A finite menu of witnesses for the same denominator
has a COMMON full-dimensional exponent grid retaining all
their respective weighted funding graphs. This allows
alternative serial orientations, helper pools or cycles to
coexist uniformly on the same infinite target family. -/
theorem joint_protected_grid {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (Q:ι→Finset ℕ) (T S:Finset ℕ) (a:ι→ℕ→ℕ) (t:ℕ→ℕ)
    (hQ:∀i∈I,PrimeSet (Q i)) (hS:PrimeSet S) (hT:∀i∈I,T⊆Q i)
    (ht:∀p∈T,0<t p) (hD:∀i∈I,Den (PowProd (Q i) (a i))=PowProd T t):
    ∃P:ℕ→ℕ,(∀r∈T,0<P r)∧
      ∀i∈I,∀k:ℕ→ℕ,
        let b:=fun r=>a i r+(if r∈T then P r*k r else 0)
        (∀r∈Q i,∀s∈Q i∪S,weight b r s=weight (a i) r s)∧
        Den (PowProd (Q i) b)=PowProd T (fun r=>t r+P r*k r):=by
  classical
  have ex(i:ι):∃P:ℕ→ℕ,i∈I→(∀r∈T,0<P r)∧
      ∀k:ℕ→ℕ,
        let b:=fun r=>a i r+(if r∈T then P r*k r else 0)
        (∀r∈Q i,∀s∈Q i∪S,weight b r s=weight (a i) r s)∧
        Den (PowProd (Q i) b)=PowProd T (fun r=>t r+P r*k r):=by
    by_cases hi:i∈I
    · have hS':PrimeSet (Q i∪S):=by
        intro r hr
        exact (mem_union.mp hr).elim (hQ i hi r) (hS r)
      obtain ⟨P,hP,hGrid⟩:=protected_topology_grid (hQ i hi) (hT i hi) hS' subset_union_left (a i) t ht (hD i hi)
      exact ⟨P,fun _=>⟨hP,hGrid⟩⟩
    · exact ⟨fun _=>1,fun h=>(hi h).elim⟩
  choose P hP using ex
  let C (r:ℕ):ℕ:=∏i∈I,P i r
  have hC (r:ℕ) (hr:r∈T):0<C r:=prod_pos (fun i hi=>(hP i hi).1 r hr)
  refine ⟨C,hC,?_⟩
  intro i hi k
  let l (r:ℕ):ℕ:=(C r/P i r)*k r
  have hl (r:ℕ) (hr:r∈T):P i r*l r=C r*k r:=by
    unfold l
    rw [←mul_assoc,Nat.mul_div_cancel' (dvd_prod_of_mem (fun i=>P i r) hi)]
  obtain ⟨hW,hDen⟩:=(hP i hi).2 l
  have hB:(fun r=>a i r+(if r∈T then P i r*l r else 0))=
      (fun r=>a i r+(if r∈T then C r*k r else 0)):=by
    funext r
    by_cases hr:r∈T
    · simp [hr,hl r hr]
    · simp [hr]
  rw [hB] at hW hDen
  refine ⟨hW,?_⟩
  rw [hDen]
  unfold PowProd
  apply prod_congr rfl
  intro r hr
  change r^(t r+P i r*l r)=r^(t r+C r*k r)
  rw [hl r hr]

theorem joint_topology_grid {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (Q:ι→Finset ℕ) (T:Finset ℕ) (a:ι→ℕ→ℕ) (t:ℕ→ℕ)
    (hQ:∀i∈I,PrimeSet (Q i)) (hT:∀i∈I,T⊆Q i)
    (ht:∀p∈T,0<t p) (hD:∀i∈I,Den (PowProd (Q i) (a i))=PowProd T t):
    ∃P:ℕ→ℕ,(∀r∈T,0<P r)∧
      ∀i∈I,∀k:ℕ→ℕ,
        let b:=fun r=>a i r+(if r∈T then P r*k r else 0)
        (∀r∈Q i,∀s∈Q i,weight b r s=weight (a i) r s)∧
        Den (PowProd (Q i) b)=PowProd T (fun r=>t r+P r*k r):=by
  have hs:PrimeSet (∅:Finset ℕ):=by simp [PrimeSet]
  simpa using joint_protected_grid I Q T ∅ a t hQ hs hT ht hD

#print axioms protected_topology_grid
#print axioms topology_grid
#print axioms joint_protected_grid
#print axioms joint_topology_grid
end RevisitTopologyGrid
