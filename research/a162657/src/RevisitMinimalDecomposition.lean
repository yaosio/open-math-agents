import RevisitLockedGate
namespace RevisitMinimalDecomposition
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 9000000

/-- If a legal smaller row move is taken, a legal larger move
remains possible as a legal remainder. Exact endpoint preserved. -/
theorem remainder {p e g d Z U W:ℕ} (hp:p.Prime) (hZ:0<Z) (hg:0<g)
    (hgD:g≤d) (hPay:p^d∣Z)
    (hEq:Z*G p (e+d+1)=W*p^d*G p (e+1))
    (hEU':Z*G p (e+g+1)=U*p^g*G p (e+1)):
    p^(d-g)∣U ∧ U*G p (e+g+(d-g)+1)=W*p^(d-g)*G p (e+g+1):=by
  have hGrow:=RevisitPaidTransition.stock_increase hp.two_le hg hZ hEU'
  have hU:0<U:=hZ.trans hGrow
  let k:=d-g
  have hkd:g+k=d:=by unfold k;omega
  have hPowers:p^d=p^g*p^k:=by rw [←pow_add,hkd]
  have hG0:0<G p (e+1):=Gpos _ _ (by omega)
  have hG1:0<G p (e+g+1):=Gpos _ _ (by omega)
  have hG0V:v p (G p (e+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hp.one_lt (by omega))
  have hG1V:v p (G p (e+g+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hp.one_lt (by omega))
  have hv:=congrArg (v p) hEU'
  rw [v_mul hZ hG1,v_mul (Nat.mul_pos hU (pow_pos hp.pos _)) hG0,
    v_mul hU (pow_pos hp.pos _),v_qpow hp,hG0V,hG1V] at hv
  simp at hv
  have hDle:d≤v p Z:=(hp.pow_dvd_iff_le_factorization hZ.ne').mp hPay
  have hKle:k≤v p U:=by omega
  have hPayU:p^k∣U:=(hp.pow_dvd_iff_le_factorization hU.ne').mpr hKle
  have hEqK:U*G p (e+g+k+1)=W*p^k*G p (e+g+1):=by
    have hLen:e+g+k+1=e+d+1:=by omega
    rw [hLen]
    have hpG:0<p^g*G p (e+1):=Nat.mul_pos (pow_pos hp.pos _) hG0
    apply Nat.eq_of_mul_eq_mul_right hpG
    calc
      _=(U*p^g*G p (e+1))*G p (e+d+1):=by ring
      _=(Z*G p (e+g+1))*G p (e+d+1):=by rw [←hEU']
      _=(Z*G p (e+d+1))*G p (e+g+1):=by ring
      _=(W*p^d*G p (e+1))*G p (e+g+1):=by rw [hEq]
      _=_:=by rw [hPowers];ring
  exact ⟨hPayU,hEqK⟩

/-- At each step choose the unique least positive locked period.
The only branching choice remaining is the prime itself. -/
inductive Path (p:ℕ):ℕ→ℕ→ℕ→ℕ→Prop
  | nil (e Z:ℕ):Path p e Z e Z
  | cons {e Z g W E V:ℕ} (hg:0<g) (hDiv:g∣e+1)
      (hGate:∀k:ℕ,G p (e+1)∣Z*G p k↔g∣k)
      (hPay:p^g∣Z) (hEq:Z*G p (e+g+1)=W*p^g*G p (e+1))
      (tail:Path p (e+g) W E V):Path p e Z E V

/-- Every legal row increase decomposes into minimal-period
steps, at precisely the same final exponent and stock. -/
theorem decompose {p:ℕ} (hp:p.Prime) (d:ℕ):
    ∀{e Z W:ℕ},0<Z→p^d∣Z→Z*G p (e+d+1)=W*p^d*G p (e+1)→Path p e Z (e+d) W:=by
  induction d using Nat.strong_induction_on with
  | h d ih=>
    intro e Z W hZ hPay hEq
    by_cases hd:d=0
    · subst d
      simp only [add_zero,pow_zero,mul_one] at hEq ⊢
      have hG:0<G p (e+1):=Gpos _ _ (by omega)
      have hZW:=Nat.eq_of_mul_eq_mul_right hG hEq
      subst W
      exact Path.nil _ _
    · have hd0:0<d:=Nat.pos_of_ne_zero hd
      obtain ⟨g,hg,hgL,hGate⟩:=RevisitLockedGate.exists_locked_gate (Z:=Z) hp (by omega:0<e+1)
      have hD:p^d*G p (e+1)∣Z*G p (e+1+d):=by rw [show e+1+d=e+d+1 by omega,hEq];exact ⟨W,by ring⟩
      obtain ⟨_,hgd⟩:=(RevisitLockedGate.move_iff hp (by omega) hgL hGate).mp hD
      have hgD:g≤d:=Nat.le_of_dvd hd0 hgd
      have hPayg:p^g∣Z:=(pow_dvd_pow p hgD).trans hPay
      have hLegal:p^g*G p (e+1)∣Z*G p (e+1+g):=
        (RevisitLockedGate.move_iff hp (by omega) hgL hGate).mpr ⟨hPayg,dvd_refl _⟩
      rw [show e+1+g=e+g+1 by omega] at hLegal
      let U:=Z*G p (e+g+1)/(p^g*G p (e+1))
      have hEU:U*(p^g*G p (e+1))=Z*G p (e+g+1):=Nat.div_mul_cancel hLegal
      have hEU':Z*G p (e+g+1)=U*p^g*G p (e+1):=by rw [←hEU];ring
      have hU:0<U:=hZ.trans (RevisitPaidTransition.stock_increase hp.two_le hg hZ hEU')
      obtain ⟨hPayU,hEqU⟩:=remainder hp hZ hg hgD hPay hEq hEU'
      have hTail:=ih (d-g) (by omega) (e:=e+g) hU hPayU hEqU
      have hRes:=Path.cons hg hgL hGate hPayg hEU' hTail
      have hE:e+g+(d-g)=e+d:=by omega
      rwa [hE] at hRes

#print axioms remainder
#print axioms decompose
end RevisitMinimalDecomposition
