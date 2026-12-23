import AdaptiveBinaryMenu
namespace SquarefreeLayerSharp
open Finset Polynomial Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open scoped BigOperators Nat
set_option maxHeartbeats 7000000

/-- The at-most-two overlap can occur only on nonprimitive indices.
The total cardinal loss is bounded by the number of distinct primes
of L, rather than half the number of squarefree divisor layers. -/
theorem sharp_card {p L:ℕ} (hL:0<L) (I:Finset ℕ) (R:ℕ→ℕ)
    (hI:∀d∈I,1<d∧Squarefree d∧d∣L)
    (hR:∀d∈I,(R d).Prime∧R d∣((cyclotomic d ℤ).eval (p:ℤ)).natAbs):
    I.card≤(I.image R).card+L.primeFactors.card:=by
  classical
  let K:=I.filter (fun d=>R d∣d)
  let J:=I \ K
  have hKI:K⊆I:=Finset.filter_subset _ _
  have hJI:J⊆I:=sdiff_subset
  have hPrimitive(d:ℕ)(hd:d∈J):d=orderOf (p:ZMod (R d)):=by
    have hD:¬R d∣d:=fun hh=>(Finset.mem_sdiff.mp hd).2 (Finset.mem_filter.mpr ⟨hJI hd,hh⟩)
    have ho:=CompositePrimitiveSupply.order_of_cyclo_dvd (by have h:1<d:=(hI d (hJI hd)).1;omega) (hR d (hJI hd)).1 (hR d (hJI hd)).2
    exact (ho.trans ((Nat.ordCompl_eq_self_iff_zero_or_not_dvd d (hR d (hJI hd)).1).mpr (Or.inr hD))).symm
  have hJinj:Set.InjOn R J:=by
    intro i hi j hj he
    have h1:=hPrimitive i hi
    have h2:=hPrimitive j hj
    rw [he] at h1
    omega
  have hNonprimitive(d:ℕ)(hd:d∈K):d=R d*orderOf (p:ZMod (R d)):=by
    obtain ⟨hdI,hdD⟩:=Finset.mem_filter.mp hd
    have hD:(0:ℕ)<d.factorization (R d):=(hR d hdI).1.factorization_pos_of_dvd (by have hh:1<d:=(hI d hdI).1;omega) hdD
    have hf:d.factorization (R d)≤1:=(Nat.squarefree_iff_factorization_le_one (by have hh:1<d:=(hI d hdI).1;omega)).mp (hI d hdI).2.1 _
    have ho:=CompositePrimitiveSupply.order_of_cyclo_dvd (by have hh:1<d:=(hI d hdI).1;omega) (hR d hdI).1 (hR d hdI).2
    have he:=Nat.ordProj_mul_ordCompl_eq_self d (R d)
    change (R d)^d.factorization (R d)*ordCompl[R d] d=d at he
    rw [show d.factorization (R d)=1 by omega,pow_one] at ho he
    rw [←ho] at he
    exact he.symm
  have hKinj:Set.InjOn R K:=by
    intro i hi j hj he
    have h1:=hNonprimitive i hi
    have h2:=hNonprimitive j hj
    rw [he] at h1
    omega
  have hJ: J.card≤(I.image R).card:=Finset.card_le_card_of_injOn R (fun d hd=>Finset.mem_image.mpr ⟨d,hJI hd,rfl⟩) hJinj
  have hK:K.card≤L.primeFactors.card:=Finset.card_le_card_of_injOn R (by
    intro d hd
    obtain ⟨hi,hD⟩:=Finset.mem_filter.mp hd
    exact Nat.mem_primeFactors.mpr ⟨(hR d hi).1,hD.trans (hI d hi).2.2,hL.ne'⟩) hKinj
  have hCard:J.card=I.card-K.card:=Finset.card_sdiff_of_subset hKI
  have hKle:=Finset.card_le_card hKI
  omega

/-- A squarefree stock has the sharper linear collision loss. -/
theorem root_count {p L:ℕ} (hp:p.Prime) (hp3:3≤p) (hL:0<L)
    (I:Finset ℕ) (hI:∀d∈I,1<d∧Odd d∧Squarefree d∧d∣L):
    ∃V:Finset ℕ,I.card≤V.card+L.primeFactors.card∧
      ∀r∈V,r.Prime∧r≠2∧r≠p∧r∣G p L∧v p (r+1)≤1:=by
  classical
  have ex(d:ℕ)(hd:d∈I):∃r:ℕ,r.Prime∧r∣((cyclotomic d ℤ).eval (p:ℤ)).natAbs∧v p (r+1)≤1:=
    SquarefreeLayerResidue.low_root hp hp3 (hI d hd).1 (hI d hd).2.2.1
  let R:=fun d:ℕ=>if hd:d∈I then Classical.choose (ex d hd) else 0
  have hR(d:ℕ)(hd:d∈I):(R d).Prime∧R d∣((cyclotomic d ℤ).eval (p:ℤ)).natAbs∧v p (R d+1)≤1:=by
    unfold R
    rw [dif_pos hd]
    exact Classical.choose_spec (ex d hd)
  refine ⟨I.image R,sharp_card hL I R (fun d hd=>⟨(hI d hd).1,(hI d hd).2.2.1,(hI d hd).2.2.2⟩)
    (fun d hd=>⟨(hR d hd).1,(hR d hd).2.1⟩),?_⟩
  intro r hr
  obtain ⟨d,hd,rfl⟩:=mem_image.mp hr
  have hP:=hR d hd
  have hdI:=hI d hd
  have hFund:R d∣G p L:=hP.2.1.trans (SquarefreeLayerResidue.cyclo_funds hp.one_lt hdI.1 hdI.2.2.2)
  have hPay:R d∣G p d:=hP.2.1.trans (SquarefreeLayerResidue.cyclo_funds hp.one_lt hdI.1 (dvd_refl _))
  have h2:R d≠2:=by
    intro he
    have hm:=Nat.mod_eq_zero_of_dvd (he ▸ hPay :2∣G p d)
    rw [G_mod_one (by decide :1<2) (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))] at hm
    have hh:=Nat.odd_iff.mp hdI.2.1
    omega
  have hNotP:R d≠p:=fun he=>own_not_dvd hp.one_lt (by omega) (he ▸ hPay)
  exact ⟨hP.1,h2,hNotP,hFund,hP.2.2⟩
theorem sharper_source_strip {p q b T U K g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hb:0<b) (hT:0<T) (hU:0<U) (hTQ:q∣G 2 T) (hUQ:q∣G 2 U)
    (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l) (hSame:v q (G 2 T)=v q (G 2 U))
    (hDiff:v p (G 2 T)%g≠v p (G 2 U)%g) (hK:max T U-1≤K)
    (I:Finset ℕ) (hCard:max T U*q^K+(b+v q (G 2 T)+K+1).primeFactors.card≤I.card)
    (hI:∀d∈I,1<d∧Odd d∧Squarefree d∧d∣b+v q (G 2 T)+K+1):
    ∀a:ℕ,0<a→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  have hq3:3≤q:=by omega
  obtain ⟨V,hVC,hV⟩:=root_count hq hq3 (by omega :0<b+v q (G 2 T)+K+1) I hI
  let W:=V.erase p
  have hWC:max T U*q^K-1≤W.card:=by
    unfold W
    by_cases h:p∈V
    · rw [Finset.card_erase_of_mem h];omega
    · rw [Finset.erase_eq_of_notMem h];omega
  have hBound:max T U*q^(K-(W.filter (fun r=>v q (r+1)=1)).card)≤max T U*q^K:=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq.pos (Nat.sub_le _ _))
  intro a ha
  exact AdaptiveBinaryMenu.low_stock hp hq hpq hp3 ha hb hT hU hTQ hUQ hg hGate hSame hDiff hK W (by omega) (by
    intro r hr
    have hrp: r≠p:=(Finset.mem_erase.mp hr).1
    obtain ⟨hP,h2,hq',hD,hV⟩:=hV r (Finset.mem_erase.mp hr).2
    exact ⟨hP,h2,hrp,hq',hD,hV⟩)

#print axioms sharper_source_strip
#print axioms sharp_card
#print axioms root_count
end SquarefreeLayerSharp
