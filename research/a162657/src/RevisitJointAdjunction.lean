import RevisitTopologyGrid
import TwoWitnessAdjunction
namespace RevisitJointAdjunction
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid DenominatorDeletion ThresholdDeletion
set_option maxHeartbeats 12000000

/-- A finite witness menu that can adjoin every exponent of
a fresh prime extends over a common independent grid of the
old target exponents. The finite menu's graph and fresh-prime
credit remain exact under all grid shifts. This gives a full
unrestricted exponent axis for the new prime, rather than
merely another sparse congruence strip. -/
theorem universal_axis {ι:Type*} [DecidableEq ι] (I:Finset ι)
    (Q:ι→Finset ℕ) (T:Finset ℕ) (a:ι→ℕ→ℕ) (t:ℕ→ℕ)
    (hQ:∀i∈I,PrimeSet (Q i)) (hT:∀i∈I,T⊆Q i)
    (ht:∀p∈T,0<t p) (hD:∀i∈I,Den (PowProd (Q i) (a i))=PowProd T t)
    {q:ℕ} (hq:q.Prime) (hFresh:∀i∈I,q∉Q i)
    (hMenu:∀b:ℕ,∃i∈I,∀r∈T,
      v r (G q (b+loss (weight (a i)) (Q i) q+1))=0):
    ∃P:ℕ→ℕ,(∀r∈T,0<P r)∧∀k:ℕ→ℕ,∀b:ℕ,
      ∃m:ℕ,0<m∧Den m=PowProd T (fun r=>t r+P r*k r)*q^b:=by
  classical
  have hS:PrimeSet ({q}:Finset ℕ):=by intro r hr;simpa using (mem_singleton.mp hr).symm ▸ hq
  obtain ⟨P,hP,hGrid⟩:=RevisitTopologyGrid.joint_protected_grid I Q T {q} a t hQ hS hT ht hD
  refine ⟨P,hP,?_⟩
  intro k b
  obtain ⟨i,hi,hQuiet⟩:=hMenu b
  let c:=fun r=>a i r+(if r∈T then P r*k r else 0)
  obtain ⟨hWeight,hDen⟩:=hGrid i hi k
  have hC:0<PowProd (Q i) c:=pow_prod_pos (hQ i hi) c
  have hCoprime:(PowProd (Q i) c).Coprime q:=by
    unfold PowProd
    apply Nat.Coprime.prod_left
    intro r hr
    exact ((Nat.coprime_primes (hQ i hi r hr) hq).mpr (fun he=>hFresh i hi (he ▸ hr))).pow_left _
  have hCredit:v q (sig (PowProd (Q i) c))=loss (weight (a i)) (Q i) q:=by
    rw [sigma_product (hQ i hi)]
    unfold v
    rw [Nat.factorization_prod_apply (fun r _=>(Gpos r _ (by omega)).ne')]
    change loss (weight c) (Q i) q=loss (weight (a i)) (Q i) q
    exact sum_congr rfl (fun r hr=>hWeight r hr q (mem_union_right _ (mem_singleton_self _)))
  refine ⟨PowProd (Q i) c*q^(b+v q (sig (PowProd (Q i) c))),
    Nat.mul_pos hC (pow_pos hq.pos _),?_⟩
  have hTarget:PrimeSet T:=fun r hr=>hQ i hi r (hT i hi hr)
  have hApp:=TwoWitnessAdjunction.append hC hq hCoprime (b:=b) (by
    intro r hr
    rw [gpow hq,hCredit]
    have hDen':Den (PowProd (Q i) c)=PowProd T (fun r=>t r+P r*k r):=hDen
    rw [hDen',powprod_v hTarget] at hr
    have hrT:r∈T:=by
      by_contra! hNo
      rw [if_neg hNo] at hr
      omega
    exact hQuiet r hrT)
  rw [hApp,hDen]

#print axioms universal_axis
end RevisitJointAdjunction
