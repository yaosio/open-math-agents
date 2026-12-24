import DirectNeutralRefinement
import RevisitLayerDescendants
namespace RevisitBinaryCoupon
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000

/-- A squarefree unit-credit coupon for a fixed pair can be chosen with
funding half-period coprime to ANY prescribed positive modulus, not
merely the cross gate. In particular a prescribed modulus may contain q.
The q residue is 2, so both q∤r+1 and q∤r−1. -/
theorem exists_coupon {p q B:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp2:p≠2)
    (hB:0<B):
    ∃d r:ℕ,0<d ∧ d.Coprime B ∧ r.Prime ∧ q<r ∧ r.Coprime (p*q) ∧
      v p (sig r)=1 ∧ v q (sig r)=0 ∧ r∣G 2 d := by
  classical
  have hq5:4<q:=by
    have hp3:2<p:=by have:=hp.two_le;omega
    have hq2:q≠2:=by omega
    have ho:=Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    omega
  let S:=insert 2 (insert p (B.primeFactors.erase q))
  have hS:PrimeSet S:=by
    intro x hx
    simp [S] at hx
    rcases hx with rfl|rfl|hx
    · decide
    · exact hp
    · exact hx.2.1
  have hqS:q∉S:=by simp [S,show q≠2 by omega,hpq.ne']
  let j:=fun l:ℕ=>if l=2 then 3 else 1
  obtain ⟨x,hx,hX⟩:=SquarefreeMixedProfile.mixed_crt hS j
  let D:=PowProd S (fun l=>j l+1)
  have hD:0<D:=pow_prod_pos hS _
  have hqD:q.Coprime D:=by
    unfold D PowProd
    exact Nat.Coprime.prod_right (fun l hl=>((Nat.coprime_primes hq (hS l hl)).mpr (fun he=>hqS (he.symm ▸ hl))).pow_right _)
  let y:=Nat.chineseRemainder hqD 2 x
  have hqC:(2:ℕ).Coprime q:=(Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have hy:y.val.Coprime (q*D):=
    (A162657SquarefreeProfileClass.coprime_modEq y.prop.1 hqC).mul_right
      (A162657SquarefreeProfileClass.coprime_modEq y.prop.2 hx)
  obtain ⟨r,hrB,hr,hrY⟩:=Nat.forall_exists_prime_gt_and_modEq (p+q+B+2)
    (Nat.mul_pos hq.pos hD).ne' hy
  have hV:∀l∈S,v l (r+1)=j l:=by
    intro l hl
    have hR:=((hrY.of_dvd (dvd_mul_left D q)).trans y.prop.2)
    have hh:=((hR.of_dvd (dvd_prod_of_mem _ hl)).trans (hX l hl))
    exact SquarefreeMixedProfile.exact_mixed (hS l hl) (fun h=>False.elim (by unfold j at h;split at h <;> omega)) hh
  have hRq:r≡2 [MOD q]:=(hrY.of_dvd (dvd_mul_right q D)).trans y.prop.1
  have hrq:q<r:=by omega
  have hNoQ:¬q∣r+1:=by
    intro h
    have hh:=hRq.add (Nat.ModEq.refl 1)
    have h3:q∣3:=Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
    exact Nat.not_le_of_gt (by omega : 3<q) (Nat.le_of_dvd (by decide) h3)
  have hNoQ':¬q∣r-1:=by
    intro h
    have hh:r≡1 [MOD q]:=(Nat.modEq_iff_dvd' (by omega : 1≤r)).mpr h |>.symm
    have h1:(1:ℕ)%q=2%q:=hh.symm.trans hRq
    rw [Nat.mod_eq_of_lt (by omega : 1<q),Nat.mod_eq_of_lt (by omega : 2<q)] at h1
    omega
  have hNeg:∀l∈S,l∣r+1:=by
    intro l hl
    apply (hS l hl).dvd_iff_one_le_factorization (Nat.succ_ne_zero r) |>.mpr
    change 1≤v l (r+1)
    rw [hV l hl]
    unfold j
    split <;> omega
  have hpR:p∣r+1:=hNeg p (by simp [S])
  have hr8:r%8=7:=by
    have hv:v 2 (r+1)=3:=by simpa [j] using hV 2 (by simp [S])
    have hD8:(2:ℕ)^3∣r+1:=Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r) |>.mpr (by change 3≤v 2 (r+1);omega)
    norm_num at hD8
    omega
  have hr4:r%4=3:=by omega
  have hd:0<r/2:=by omega
  let _ : Fact r.Prime:=⟨hr⟩
  have hLeg:legendreSym r 2=1:=by
    rw [legendreSym.at_two (by omega),ZMod.χ₈_nat_eq_if_mod_eight]
    omega
  have hPow:=(legendreSym.eq_pow r 2).symm
  rw [hLeg] at hPow
  have hMod:2^(r/2)≡1 [MOD r]:=(ZMod.natCast_eq_natCast_iff _ _ r).mp (by push_cast;simpa using hPow)
  have hF:r∣2^(r/2)-1:=(mod_one_iff_dvd_sub_one hr.one_lt (pow_pos (by decide) _)).mp
    (by simpa [Nat.ModEq,Nat.mod_eq_of_lt hr.one_lt] using hMod)
  have hFund:r∣G 2 (r/2):=by
    rw [←G_sub_one _ _ (by decide:1≤2)] at hF
    simpa using hF
  have hC:(r/2).Coprime B:=by
    apply Nat.coprime_of_dvd
    intro l hl hld hlB
    have hf:l∣r-1:=by rw [show r-1=2*(r/2) by omega];exact dvd_mul_of_dvd_right hld _
    by_cases he:l=q
    · subst l;exact hNoQ' hf
    · have hln:l∣r+1:=hNeg l (by simp [S,he,Nat.mem_primeFactors.mpr ⟨hl,hlB,hB.ne'⟩])
      have ht:=Nat.dvd_sub hln hf
      rw [show r+1-(r-1)=2 by omega] at ht
      have he:l=2:=(Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp ht
      subst l
      have hh:=Nat.mod_eq_zero_of_dvd hld
      omega
  refine ⟨r/2,r,hd,hC,hr,hrq,((Nat.coprime_primes hr hp).mpr (by omega)).mul_right
    ((Nat.coprime_primes hr hq).mpr hrq.ne'),?_,?_,hFund⟩
  · rw [sigprime hr,hV p (by simp [S])]
    simp [j,hp2]
  · rw [sigprime hr]
    exact Nat.factorization_eq_zero_of_not_dvd hNoQ

#print axioms exists_coupon
end RevisitBinaryCoupon

namespace RevisitBinaryCoupon
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset

/-- For EVERY odd ordered pair p<q, sufficiently high activated
p-adic source lengths at q are completely soluble: all receiver
exponents a, not merely residue strips in a. The threshold is
independent of the cofactor D and both target exponents. Unlike
binary-only steering, equal binary return orders cause no issue. -/
theorem all_high_source {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p):
    ∃K:ℕ,∀a b D:ℕ,0<a→0<b→0<D→(q:ZMod p)^D=1→D*p^K∣b+1→
      ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨g,hg,hGate,_⟩:=RevisitRankNeutral.exact_return Nat.prime_two hq (by omega)
  obtain ⟨e,he,hEGate,_⟩:=RevisitRankNeutral.exact_return hp hq hpq.ne
  obtain ⟨L,r,hL,hLC,hr,hrq,hrC,hRp,hRq,hRF⟩:=exists_coupon hp hq hpq (by omega) (by omega:0<g)
  have hQuiet:¬q∣G 2 L:=by
    intro h
    have hD:g∣L:=(hGate _).mp h
    have hOne:g=1:=Nat.eq_one_of_dvd_coprimes hLC hD (dvd_refl _)
    omega
  have hR2:r.Coprime 2:=(Nat.coprime_primes hr Nat.prime_two).mpr (by omega)
  have hRbound:r≤p^(r+1):=by
    have hA:r≤2^r:=r.lt_two_pow_self.le
    have hB:2^r≤p^r:=Nat.pow_le_pow_left (by omega) _
    exact hA.trans (hB.trans (Nat.pow_le_pow_right hp.pos (by omega)))
  let I:=r
  let E:=L-1
  refine ⟨I+E,?_⟩
  intro a b D ha hb hD hAct hStock
  let _ : Fact q.Prime := ⟨hq⟩
  have hSign:(p:ZMod q)≠1∧(p:ZMod q)≠ -1:=by
    constructor
    · intro h
      have hh:p%q=1%q:=(ZMod.natCast_eq_natCast_iff p 1 q).mp (by simpa using h)
      rw [Nat.mod_eq_of_lt hpq,Nat.mod_eq_of_lt hq.one_lt] at hh
      omega
    · intro h
      have hh:((p+1:ℕ):ZMod q)=0:=by push_cast;rw [h];norm_num
      have hDiv:q∣p+1:=(ZMod.natCast_eq_zero_iff _ _).mp hh
      have hLt:p+1<q:=by
        have hpO:=Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        have hqO:=Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
        omega
      exact Nat.not_dvd_of_pos_of_lt (by omega) hLt hDiv
  have hF:0<G q (b+1):=Gpos _ _ (by omega)
  let M:=a+v p (G q (b+1))+v p (G 2 L)+1
  by_cases hBlock:q∣G p M
  · have hNot:¬q∣G p (M+1):=by
      intro h
      have h1: e∣M:=(hEGate _).mp hBlock
      have h2:e∣M+1:=(hEGate _).mp h
      have hh:=Nat.dvd_sub h2 h1
      rw [show M+1-M=1 by omega] at hh
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hh
    have hPay:r∣G q (b+1)*sig r*G 2 L:=dvd_mul_of_dvd_right hRF _
    have hBound:∀s:ℕ,s.Prime→s∣r→s≤p^(I+1):=by
      intro s hs h
      have hh:= (Nat.prime_dvd_prime_iff_eq hs hr).mp h
      simpa [hh,I] using hRbound
    exact RevisitLayerDescendants.universal_cyclic_bank hp hq hpq.ne hp3 (by omega) ha hb hD hL hAct hSign hStock
      hr.pos hrC hR2 hBound hPay hRq (by unfold E;omega) hQuiet (by
      rw [hRp]
      simpa [M,add_assoc,add_comm,add_left_comm] using hNot)
  · exact RevisitLayerDescendants.universal_cyclic_bank hp hq hpq.ne hp3 (by omega) ha hb hD hL hAct hSign hStock
      (H:=1) (by decide) (by simp) (by simp) (by intro s hs h;exact False.elim (hs.not_dvd_one h))
      (one_dvd _) (by simp [sig,v]) (by unfold E;omega) hQuiet (by simpa [sig,v,M] using hBlock)

#print axioms all_high_source
end RevisitBinaryCoupon

namespace RevisitBinaryCoupon
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset

/-- The only source hypothesis needed for the uniform high
valuation branch is activation at p and a sufficiently high
p-adic valuation of b+1. Removing p-powers from the source
length preserves activation by Frobenius. -/
theorem high_valuation_reduction {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p):
    ∃K:ℕ,∀a b:ℕ,0<a→0<b→p∣G q (b+1)→K≤v p (b+1)→
      ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨K,hK⟩:=all_high_source hp hq hpq hp3
  refine ⟨K,?_⟩
  intro a b ha hb hActive hVal
  have hDiv:p^K∣b+1:=(hp.pow_dvd_iff_le_factorization (by omega :b+1≠0)).mpr hVal
  obtain ⟨D,hD⟩:=hDiv
  have hD0:0<D:=by
    by_contra! h
    rw [show D=0 by omega,mul_zero] at hD
    omega
  have hPowDiv:p∣q^(b+1)-1:=by rw [←G_sub_one _ _ hq.one_lt.le];exact dvd_mul_of_dvd_right hActive _
  let _ : Fact p.Prime:=⟨hp⟩
  have hZ:((q^(b+1)-1:ℕ):ZMod p)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hPowDiv
  push_cast [Nat.cast_sub (Nat.one_le_pow _ _ hq.pos)] at hZ
  have hQ:(q:ZMod p)^(b+1)=1:=sub_eq_zero.mp hZ
  rw [hD,mul_comm,pow_mul] at hQ
  have hFrob (x:ZMod p) (j:ℕ):x^(p^j)=x:=by
    induction j with
    | zero=>simp
    | succ j ih=>rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  rw [hFrob] at hQ
  exact hK a b D ha hb hD0 hQ (by rw [hD,mul_comm])

#print axioms high_valuation_reduction
end RevisitBinaryCoupon
