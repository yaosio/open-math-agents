import CriticalSquarefreePaths
namespace RevisitTargetwardCoalitions
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid ThresholdDeletion DenominatorDeletion CriticalSquarefreePaths
set_option maxHeartbeats 10000000

/-- Arbitrary powered minimal witnesses have a weighted cut
obstruction: every nonempty auxiliary coalition has an
outgoing receiver whose aggregate loss exceeds its slack. -/
theorem critical_cut {Q T U:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (a t:ℕ→ℕ) (ht:∀p∈T,0<t p) (hD:Den (PowProd Q a)=PowProd T t)
    (hMin:irreducible Q T a t) (hU:U⊆Q) (hN:U.Nonempty) (hDis:Disjoint U T):
    ∃p∈Q,p∉U∧slack Q T a p<loss (weight a) U p:=by
  by_contra! hNo
  apply hMin U hN hU hDis
  apply (deletion_iff hQ hT hU hDis a t ht hD).mpr
  intro p hp hnp
  exact hNo p hp hnp

/-- Positive-credit graph paths oriented toward some target.
No rank, parity or squarefree constraint is imposed. -/
inductive TargetPath (Q T:Finset ℕ) (a:ℕ→ℕ):ℕ→Prop
  | target {p:ℕ}:p∈T→TargetPath Q T a p
  | edge {r p:ℕ}:r∈Q→p∈Q→0<weight a r p→TargetPath Q T a p→TargetPath Q T a r

/-- Every row of an arbitrary unitary-subset-minimal witness
has a positive-credit path to a target. If a collection of
vertices has no path to a target, it is a nonempty dispensable
sink coalition: its outgoing credits are all zero. -/
theorem all_targetward {Q T:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (a t:ℕ→ℕ) (ht:∀p∈T,0<t p) (hD:Den (PowProd Q a)=PowProd T t)
    (hMin:irreducible Q T a t):∀r∈Q,TargetPath Q T a r:=by
  classical
  intro r hr
  by_contra! hNo
  let U:=Q.filter (fun r=>¬TargetPath Q T a r)
  have hU:U⊆Q:=filter_subset _ _
  have hN:U.Nonempty:=⟨r,mem_filter.mpr ⟨hr,hNo⟩⟩
  have hDis:Disjoint U T:=disjoint_left.mpr (by
    intro p hp hpT
    exact (mem_filter.mp hp).2 (TargetPath.target hpT))
  obtain ⟨p,hp,hpU,hCut⟩:=critical_cut hQ hT a t ht hD hMin hU hN hDis
  have hPath:TargetPath Q T a p:=by
    by_contra! hNo
    exact hpU (mem_filter.mpr ⟨hp,hNo⟩)
  have hZero:loss (weight a) U p=0:=by
    unfold loss
    apply sum_eq_zero
    intro s hs
    by_contra! hPos
    have hW:0<weight a s p:=Nat.pos_of_ne_zero hPos
    exact (mem_filter.mp hs).2 (TargetPath.edge (hU hs) hp hW hPath)
  omega

/-- A mixed powered witness is minimum precisely when a
threshold cascade from every auxiliary touches some target.
This is the prior polynomial-round deletion test expressed
as a complete obstruction for minimality, rather than only
single-row criticality. -/
theorem irreducible_iff_cascade {Q T:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (a t:ℕ→ℕ) (ht:∀p∈T,0<t p) (hD:Den (PowProd Q a)=PowProd T t):
    irreducible Q T a t↔
      ∀r∈Q,¬Disjoint (closure Q (weight a) (slack Q T a) {r}) T:=by
  have h:=removable_iff hQ hT a t ht hD
  constructor
  · intro hMin r hr hDis
    obtain ⟨U,hN,hU,hUT,hDel⟩:=h.mpr ⟨r,hr,hDis⟩
    exact hMin U hN hU hUT hDel
  · intro hAll U hN hU hUT hDel
    obtain ⟨r,hr,hDis⟩:=h.mp ⟨U,hN,hU,hUT,hDel⟩
    exact hAll r hr hDis

/-- Positive-credit paths originating at target rows. -/
inductive FromTarget (Q T:Finset ℕ) (a:ℕ→ℕ):ℕ→Prop
  | target {p:ℕ}:p∈T→FromTarget Q T a p
  | edge {r p:ℕ}:r∈Q→p∈Q→0<weight a r p→FromTarget Q T a r→FromTarget Q T a p

/-- Any set of rows that cannot be reached from a target
has integral abundancy on its own. Its entire debt is paid
internally because no reachable row supplies it. If no
nonempty auxiliary-only multiperfect block exists, every
row is financed from a target along some directed path. -/
theorem source_or_targetward {Q T:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (a t:ℕ→ℕ) (ht:∀p∈T,0<t p) (hD:Den (PowProd Q a)=PowProd T t):
    (∀r∈Q,FromTarget Q T a r)∨
    ∃U:Finset ℕ,U.Nonempty∧U⊆Q∧Disjoint U T∧Den (PowProd U a)=1:=by
  classical
  by_cases hAll:∀r∈Q,FromTarget Q T a r
  · exact Or.inl hAll
  · right
    let U:=Q.filter (fun r=>¬FromTarget Q T a r)
    push_neg at hAll
    obtain ⟨r,hr,hNo⟩:=hAll
    have hU:U⊆Q:=filter_subset _ _
    have hN:U.Nonempty:=⟨r,mem_filter.mpr ⟨hr,hNo⟩⟩
    have hDis:Disjoint U T:=disjoint_left.mpr (by
      intro p hp hpT
      exact (mem_filter.mp hp).2 (FromTarget.target hpT))
    have hUP:PrimeSet U:=fun p hp=>hQ p (hU hp)
    have hTP:PrimeSet T:=fun p hp=>hQ p (hT hp)
    refine ⟨U,hN,hU,hDis,?_⟩
    apply Nat.eq_of_factorization_eq (den_pos (pow_prod_pos hUP a)).ne' (by decide: (1:ℕ)≠0)
    intro p
    change v p (Den (PowProd U a))=v p 1
    rw [valuation hUP a p,show v p 1=0 by simp [v]]
    by_cases hp:p∈U
    · have hpQ:=hU hp
      have hpT:p∉T:=fun hh=>disjoint_left.mp hDis hp hh
      have hOld:=DenominatorDeletion.valuation hQ a p
      rw [hD,powprod_v hTP,if_pos hpQ,if_neg hpT] at hOld
      have hSplit:=loss_split hU a p
      have hZero:loss (weight a) (Q\U) p=0:=by
        unfold loss
        apply sum_eq_zero
        intro s hs
        obtain ⟨hsQ,hsU⟩:=mem_sdiff.mp hs
        have hSR:FromTarget Q T a s:=by
          by_contra! hNo
          exact hsU (mem_filter.mpr ⟨hsQ,hNo⟩)
        by_contra! hPos
        exact (mem_filter.mp hp).2 (FromTarget.edge hsQ hpQ (Nat.pos_of_ne_zero hPos) hSR)
      rw [hZero,zero_add] at hSplit
      rw [if_pos hp,hSplit,←hOld]
    · simp [hp]

/-- In a subset-minimal witness, either a multiperfect
auxiliary-only bank exists or each row lies on a directed
target-to-target walk. In the single-target case this gives
strong connectivity to that target. -/
theorem target_sandwich {Q T:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q)
    (a t:ℕ→ℕ) (ht:∀p∈T,0<t p) (hD:Den (PowProd Q a)=PowProd T t)
    (hMin:irreducible Q T a t)
    (hNo:∀U:Finset ℕ,U.Nonempty→U⊆Q→Disjoint U T→Den (PowProd U a)≠1):
    ∀r∈Q,FromTarget Q T a r∧TargetPath Q T a r:=by
  have hFrom:∀r∈Q,FromTarget Q T a r:=(source_or_targetward hQ hT a t ht hD).resolve_right (by
    rintro ⟨U,hN,hU,hDis,hEq⟩
    exact hNo U hN hU hDis hEq)
  exact fun r hr=>⟨hFrom r hr,all_targetward hQ hT a t ht hD hMin r hr⟩

/-- Explicit credit paths, including the length-zero path. -/
def CreditReach (Q:Finset ℕ) (a:ℕ→ℕ) (r p:ℕ):Prop:=
  Relation.ReflTransGen (fun r p=>r∈Q∧p∈Q∧0<weight a r p) r p

theorem from_endpoint {Q T:Finset ℕ} {a:ℕ→ℕ} {r:ℕ}
    (h:FromTarget Q T a r):∃p∈T,CreditReach Q a p r:=by
  induction h with
  | target hp=>exact ⟨_,hp,Relation.ReflTransGen.refl⟩
  | edge hr hp hw _ ih=>
    obtain ⟨s,hs,hPath⟩:=ih
    exact ⟨s,hs,hPath.tail ⟨hr,hp,hw⟩⟩

theorem to_endpoint {Q T:Finset ℕ} {a:ℕ→ℕ} {r:ℕ}
    (h:TargetPath Q T a r):∃p∈T,CreditReach Q a r p:=by
  induction h with
  | target hp=>exact ⟨_,hp,Relation.ReflTransGen.refl⟩
  | edge hr hp hw _ ih=>
    obtain ⟨s,hs,hPath⟩:=ih
    exact ⟨s,hs,Relation.ReflTransGen.head ⟨hr,hp,hw⟩ hPath⟩

/-- In the two-target case with no autonomous multiperfect
auxiliary bank, every powered row is either strongly connected
to one of the two target vertices, or lies on a directed
bridge between them. All non-target strong components
therefore lie between target components. -/
theorem two_target_topology {Q:Finset ℕ} {p q:ℕ} (hQ:PrimeSet Q) (hT:({p,q}:Finset ℕ)⊆Q)
    (a t:ℕ→ℕ) (ht:∀r∈({p,q}:Finset ℕ),0<t r)
    (hD:Den (PowProd Q a)=PowProd ({p,q}:Finset ℕ) t)
    (hMin:irreducible Q ({p,q}:Finset ℕ) a t)
    (hNo:∀U:Finset ℕ,U.Nonempty→U⊆Q→Disjoint U ({p,q}:Finset ℕ)→Den (PowProd U a)≠1):
    ∀r∈Q,
      (CreditReach Q a p r∧CreditReach Q a r p)∨
      (CreditReach Q a q r∧CreditReach Q a r q)∨
      (CreditReach Q a p r∧CreditReach Q a r q)∨
      (CreditReach Q a q r∧CreditReach Q a r p):=by
  intro r hr
  obtain ⟨hFrom,hTo⟩:=target_sandwich hQ hT a t ht hD hMin hNo r hr
  obtain ⟨s,hs,hF⟩:=from_endpoint hFrom
  obtain ⟨w,hw,hW⟩:=to_endpoint hTo
  simp only [mem_insert,mem_singleton] at hs hw
  rcases hs with rfl|rfl <;> rcases hw with rfl|rfl
  · exact Or.inl ⟨hF,hW⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hF,hW⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hF,hW⟩))
  · exact Or.inr (Or.inl ⟨hF,hW⟩)

/-- Abstract consequence of the two-target topology: mutual
target reachability places every vertex in their common
strongly connected component. -/
theorem merged_target_core {Q:Finset ℕ} {a:ℕ→ℕ} {p q:ℕ}
    (hTopology:∀r∈Q,
      (CreditReach Q a p r∧CreditReach Q a r p)∨
      (CreditReach Q a q r∧CreditReach Q a r q)∨
      (CreditReach Q a p r∧CreditReach Q a r q)∨
      (CreditReach Q a q r∧CreditReach Q a r p))
    (hpq:CreditReach Q a p q) (hqp:CreditReach Q a q p):
    ∀r∈Q,CreditReach Q a p r∧CreditReach Q a r p:=by
  intro r hr
  rcases hTopology r hr with hp|hq|hpq'|hqp'
  · exact hp
  · exact ⟨hpq.trans hq.1,hq.2.trans hqp⟩
  · exact ⟨hpq'.1,hpq'.2.trans hqp⟩
  · exact ⟨hpq.trans hqp'.1,hqp'.2⟩

/-- If the targets are incomparable, every row lies in
exactly one target component and no outgoing credit may
cross between those components. -/
theorem incomparable_target_components {Q:Finset ℕ} {a:ℕ→ℕ} {p q:ℕ}
    (hTopology:∀r∈Q,
      (CreditReach Q a p r∧CreditReach Q a r p)∨
      (CreditReach Q a q r∧CreditReach Q a r q)∨
      (CreditReach Q a p r∧CreditReach Q a r q)∨
      (CreditReach Q a q r∧CreditReach Q a r p))
    (hpq:¬CreditReach Q a p q) (hqp:¬CreditReach Q a q p):
    (∀r∈Q,
      (CreditReach Q a p r∧CreditReach Q a r p∧¬CreditReach Q a q r)∨
      (CreditReach Q a q r∧CreditReach Q a r q∧¬CreditReach Q a p r))∧
    (∀r∈Q,∀s∈Q,CreditReach Q a p r→CreditReach Q a q s→
      weight a r s=0∧weight a s r=0):=by
  have hEach:∀r∈Q,
      (CreditReach Q a p r∧CreditReach Q a r p∧¬CreditReach Q a q r)∨
      (CreditReach Q a q r∧CreditReach Q a r q∧¬CreditReach Q a p r):=by
    intro r hr
    rcases hTopology r hr with hp|hq|hpq'|hqp'
    · exact Or.inl ⟨hp.1,hp.2,fun h=>hqp (h.trans hp.2)⟩
    · exact Or.inr ⟨hq.1,hq.2,fun h=>hpq (h.trans hq.2)⟩
    · exact (hpq (hpq'.1.trans hpq'.2)).elim
    · exact (hqp (hqp'.1.trans hqp'.2)).elim
  refine ⟨hEach,?_⟩
  intro r hr s hs hpr hqs
  have hrp:CreditReach Q a r p:=(hEach r hr).elim (fun h=>h.2.1) (fun h=>(h.2.2 hpr).elim)
  have hsq:CreditReach Q a s q:=(hEach s hs).elim (fun h=>(h.2.2 hqs).elim) (fun h=>h.2.1)
  constructor
  · by_contra! hPos
    exact hpq ((hpr.tail ⟨hr,hs,Nat.pos_of_ne_zero hPos⟩).trans hsq)
  · by_contra! hPos
    exact hqp ((hqs.tail ⟨hs,hr,Nat.pos_of_ne_zero hPos⟩).trans hrp)

/-- Cutting off any ancestry-closed group of prime rows
preserves the exact denominator exponents of every target
inside that group. No incoming credit from omitted rows is
needed, and no minimality assumption is required. -/
theorem ancestral_cut {Q T U:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q) (hU:U⊆Q)
    (a t:ℕ→ℕ) (hD:Den (PowProd Q a)=PowProd T t)
    (hClosed:∀r∈Q,r∉U→∀s∈U,weight a r s=0):
    Den (PowProd U a)=PowProd (T∩U) t:=by
  classical
  have hUP:PrimeSet U:=fun p hp=>hQ p (hU hp)
  have hTP:PrimeSet T:=fun p hp=>hQ p (hT hp)
  have hUTP:PrimeSet (T∩U):=fun p hp=>hTP p (mem_inter.mp hp).1
  apply Nat.eq_of_factorization_eq (den_pos (pow_prod_pos hUP a)).ne' (pow_prod_pos hUTP t).ne'
  intro p
  change v p (Den (PowProd U a))=v p (PowProd (T∩U) t)
  rw [valuation hUP a p,powprod_v hUTP]
  by_cases hp:p∈U
  · have hOld:=valuation hQ a p
    rw [hD,powprod_v hTP,if_pos (hU hp)] at hOld
    have hSplit:=loss_split hU a p
    have hZero:loss (weight a) (Q\U) p=0:=by
      unfold loss
      apply sum_eq_zero
      intro r hr
      exact hClosed r (mem_sdiff.mp hr).1 (mem_sdiff.mp hr).2 p hp
    rw [hZero,zero_add] at hSplit
    rw [if_pos hp,hSplit,←hOld]
    simp [mem_inter,hp]
  · simp [hp,mem_inter]

/-- If q cannot send credit along any path to p, the entire
ancestor block of p is a prime-power witness for p alone.
Every omitted row is outside its credit ancestry. This
strictly separates the serial-components case from true
mutually coupled target cores. -/
theorem separate_target_ancestry {Q:Finset ℕ} {p q:ℕ}
    (hQ:PrimeSet Q) (hT:({p,q}:Finset ℕ)⊆Q)
    (a t:ℕ→ℕ) (hD:Den (PowProd Q a)=PowProd ({p,q}:Finset ℕ) t)
    (hNo:¬CreditReach Q a q p):
    ∃U:Finset ℕ,U⊆Q∧p∈U∧q∉U∧
      Den (PowProd U a)=PowProd ({p}:Finset ℕ) t∧
      (∀r∈Q,r∉U→∀s∈U,weight a r s=0):=by
  classical
  let U:=Q.filter (fun r=>CreditReach Q a r p)
  have hU:U⊆Q:=filter_subset _ _
  have hp:p∈U:=mem_filter.mpr ⟨hT (by simp),Relation.ReflTransGen.refl⟩
  have hq:q∉U:=fun h=>hNo (mem_filter.mp h).2
  have hClosed:∀r∈Q,r∉U→∀s∈U,weight a r s=0:=by
    intro r hr hrU s hs
    by_contra! hPos
    have hW:0<weight a r s:=Nat.pos_of_ne_zero hPos
    have hPath:CreditReach Q a r p:=Relation.ReflTransGen.head ⟨hr,hU hs,hW⟩ (mem_filter.mp hs).2
    exact hrU (mem_filter.mpr ⟨hr,hPath⟩)
  have hEq:({p,q}:Finset ℕ)∩U={p}:=by
    ext s
    simp only [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨(rfl|rfl),hs⟩
      · rfl
      · exact (hq hs).elim
    · rintro rfl
      exact ⟨Or.inl rfl,hp⟩
  have hDen:=ancestral_cut hQ hT hU a t hD hClosed
  rw [hEq] at hDen
  exact ⟨U,hU,hp,hq,hDen,hClosed⟩

/-- Exact downstream ledger after cutting off a source.
All reduced denominator debt of the remaining rows gets
clipped by the source's outgoing credits, with no approximations.
Combined with ancestral_cut this is the serial composition
rule even for arbitrary powered cyclic subblocks. -/
theorem downstream_ledger {Q U:Finset ℕ} (hQ:PrimeSet Q)
    (hU:U⊆Q) (a:ℕ→ℕ) {r:ℕ} (hr:r∉U):
    v r (Den (PowProd Q a))=
      v r (Den (PowProd (Q\U) a))-loss (weight a) U r:=by
  classical
  have hVP:PrimeSet (Q\U):=fun p hp=>hQ p (mem_sdiff.mp hp).1
  rw [valuation hQ a r,valuation hVP a r,←loss_split hU a r]
  by_cases hrQ:r∈Q
  · have hrV:r∈Q\U:=mem_sdiff.mpr ⟨hrQ,hr⟩
    rw [if_pos hrQ,if_pos hrV,Nat.sub_sub]
  · have hrV:r∉Q\U:=fun h=>hrQ (mem_sdiff.mp h).1
    rw [if_neg hrQ,if_neg hrV]
    simp

/-- Constructive serial composition criterion. Ancestral
source denominator plus clipped descendant debt is not only
necessary but sufficient for exact target denominator. -/
theorem serial_composition_iff {Q T U:Finset ℕ} (hQ:PrimeSet Q) (hT:T⊆Q) (hU:U⊆Q)
    (a t:ℕ→ℕ)
    (hClosed:∀r∈Q,r∉U→∀s∈U,weight a r s=0):
    Den (PowProd Q a)=PowProd T t↔
      Den (PowProd U a)=PowProd (T∩U) t∧
      ∀r:ℕ,r∉U→v r (Den (PowProd (Q\U) a))-loss (weight a) U r=
        if r∈T then t r else 0:=by
  classical
  have hTP:PrimeSet T:=fun p hp=>hQ p (hT hp)
  have hUP:PrimeSet U:=fun p hp=>hQ p (hU hp)
  have hUTP:PrimeSet (T∩U):=fun p hp=>hTP p (mem_inter.mp hp).1
  constructor
  · intro hD
    refine ⟨ancestral_cut hQ hT hU a t hD hClosed,?_⟩
    intro r hr
    rw [←downstream_ledger hQ hU a hr,hD,powprod_v hTP]
  · rintro ⟨hSource,hDown⟩
    apply Nat.eq_of_factorization_eq (den_pos (pow_prod_pos hQ a)).ne' (pow_prod_pos hTP t).ne'
    intro r
    change v r (Den (PowProd Q a))=v r (PowProd T t)
    by_cases hr:r∈U
    · have hSplit:=loss_split hU a r
      have hZero:loss (weight a) (Q\U) r=0:=by
        unfold loss
        apply sum_eq_zero
        intro p hp
        exact hClosed p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2 r hr
      rw [hZero,zero_add] at hSplit
      have hS:=valuation hUP a r
      rw [hSource,powprod_v hUTP,if_pos hr,hSplit] at hS
      rw [valuation hQ a r,if_pos (hU hr),←hS,powprod_v hTP]
      simp [mem_inter,hr]
    · rw [downstream_ledger hQ hU a hr,hDown r hr,powprod_v hTP]

#print axioms critical_cut
#print axioms all_targetward
#print axioms irreducible_iff_cascade
#print axioms source_or_targetward
#print axioms target_sandwich
#print axioms two_target_topology
#print axioms merged_target_core
#print axioms incomparable_target_components
#print axioms ancestral_cut
#print axioms separate_target_ancestry
#print axioms downstream_ledger
#print axioms serial_composition_iff
end RevisitTargetwardCoalitions
