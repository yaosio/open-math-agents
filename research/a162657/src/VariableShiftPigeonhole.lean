import PairFundedModes
namespace VariableShiftPigeonhole
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 8000000

/-- Distinct direct residues cannot all be cancelled by a strictly
smaller set of intrinsic residues. This is a practical way to produce
the distinct effective residues in HeterogeneousShift.two_shift_choices
without requiring equal self shifts or equal intrinsic carries. -/
theorem avoid {ι:Type*} [DecidableEq ι] (I:Finset ι) (j u:ι→ℕ) (g A:ℕ)
    (hDistinct:Set.InjOn (fun i=>j i%g) I)
    (hFew:(I.image (fun i=>u i%g)).card<I.card):
    ∃i∈I,¬g∣A+j i+u i:=by
  classical
  by_contra! h
  have hu:Set.InjOn (fun i=>u i%g) I:=by
    intro i hi l hl hh
    have h1:A+j i+u i≡0 [MOD g]:=Nat.modEq_zero_iff_dvd.mpr (h i hi)
    have h2:A+j l+u l≡0 [MOD g]:=Nat.modEq_zero_iff_dvd.mpr (h l hl)
    have h3:=Nat.ModEq.add_right_cancel (show u i≡u l [MOD g] from hh) (h1.trans h2.symm)
    have h4:=Nat.ModEq.add_left_cancel' A h3
    exact hDistinct hi hl h4
  have hEq:=(Finset.card_image_of_injOn hu)
  omega

/-- A variable-source portfolio proves every receiver exponent at
the fixed source exponent b if the number of distinct direct credit
residues exceeds the number of possible intrinsic carry residues.
All banks pay their debt at their OWN adjusted source length; the
source shift may vary arbitrarily among them. No shallow cap. -/
theorem source_strip {ι:Type*} [DecidableEq ι] (I:Finset ι) (H:ι→ℕ)
    {p q b g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hb:0<b)
    (hGate:∀L,q∣G p L↔g∣L)
    (hH:∀i∈I,0<H i) (hHC:∀i∈I,(H i).Coprime (p*q))
    (hPay:∀i∈I,Den (H i)∣G q (b+v q (sig (H i))+1))
    (hDistinct:Set.InjOn (fun i=>v p (sig (H i))%g) I)
    (hFew:(I.image (fun i=>v p (G q (b+v q (sig (H i))+1))%g)).card<I.card):
    ∀a:ℕ,0<a→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  intro a ha
  let j:=fun i=>v p (sig (H i))
  let k:=fun i=>v q (sig (H i))
  let u:=fun i=>v p (G q (b+k i+1))
  obtain ⟨i,hi,hNo⟩:=avoid I j u g (a+1) hDistinct hFew
  let x:=a+u i+j i
  let y:=b+k i
  have hQuiet:¬q∣G p (x+1):=by
    intro h
    have hd:=(hGate _).mp h
    apply hNo
    have heq:a+1+j i+u i=x+1:=by unfold x;ring
    rwa [heq]
  have hz:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd hQuiet
  have hm:0<p^x*q^y*H i:=Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) (hH i hi)
  refine ⟨p^x*q^y*H i,hm,(PairFundedModes.funded_ledger hp hq hpq ha hb (hH i hi) (hHC i hi)).mpr ⟨?_,?_,?_⟩⟩
  · rfl
  · change y=b+v q (G p (x+1))+k i
    rw [hz,add_zero]
  · exact (hPay i hi).trans (dvd_mul_left _ _)

/-- Three distinct direct residues are enough whenever the actual
intrinsic carries have only two possible residues. This is the
common case before the first p-adic jump; unlike equal-shift menus
the source is allowed to move. -/
theorem three_options {ι:Type*} [DecidableEq ι] (I:Finset ι) (H:ι→ℕ)
    {p q b g c:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hb:0<b)
    (hGate:∀L,q∣G p L↔g∣L)
    (hH:∀i∈I,0<H i) (hHC:∀i∈I,(H i).Coprime (p*q))
    (hPay:∀i∈I,Den (H i)∣G q (b+v q (sig (H i))+1))
    (hDistinct:Set.InjOn (fun i=>v p (sig (H i))%g) I)
    (hCard:3≤I.card)
    (hCarry:∀i∈I,v p (G q (b+v q (sig (H i))+1))=0∨v p (G q (b+v q (sig (H i))+1))=c):
    ∀a:ℕ,0<a→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  apply source_strip I H hp hq hpq hb hGate hH hHC hPay hDistinct
  have hSub:I.image (fun i=>v p (G q (b+v q (sig (H i))+1))%g)⊆({0,c%g}:Finset ℕ):=by
    intro t ht
    obtain ⟨i,hi,rfl⟩:=mem_image.mp ht
    rcases hCarry i hi with h|h <;> simp [h]
  have hLe:=card_le_card hSub
  have hTwo:({0,c%g}:Finset ℕ).card≤2:=by
    rw [show 2=({c%g}:Finset ℕ).card+1 by simp]
    exact card_insert_le _ _
  omega
#print axioms avoid
#print axioms source_strip
#print axioms three_options
end VariableShiftPigeonhole
