import CanonicalPairObstruction
namespace CanonicalPairWitness
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 5000000

/-- Exact target valuation ledger with arbitrary non-target auxiliaries. -/
theorem aux_ledger {p q a b x y H:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (ha:0<a) (hb:0<b) (hH:0<H) (hHC:H.Coprime (p*q))
    (hDen:Den (p^x*q^y*H)=p^a*q^b):
    x=a+v p (G q (y+1))+v p (sig H) ∧ y=b+v q (G p (x+1))+v q (sig H):=by
  have hpqC:p.Coprime q:=(Nat.coprime_primes hp hq).mpr (ne_of_lt hpq)
  have hpH:p.Coprime H:=(hHC.coprime_dvd_right (dvd_mul_right p q)).symm
  have hqH:q.Coprime H:=(hHC.coprime_dvd_right (dvd_mul_left q p)).symm
  have hAH:(p^x*q^y).Coprime H:=(hpH.pow_left x).mul_left (hqH.pow_left y)
  have hA:0<p^x*q^y:=Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hM:0<p^x*q^y*H:=Nat.mul_pos hA hH
  have hP:0<G p (x+1):=Gpos _ _ (by omega)
  have hQ:0<G q (y+1):=Gpos _ _ (by omega)
  have hSig:sig (p^x*q^y*H)=G p (x+1)*G q (y+1)*sig H:=by
    rw [sigmul hAH,sigmul ((hpqC.pow_left _).pow_right _),gpow hp,gpow hq]
  have hOwnP:v p (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hp.one_lt (by omega))
  have hOwnQ:v q (G q (y+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hq.one_lt (by omega))
  have hvH1:v p H=0:=Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hpH)
  have hvH2:v q H=0:=Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hqH)
  have h1:=congrArg (v p) hDen
  rw [den_v hM (sig_pos hM),hSig,v_mul (Nat.mul_pos hP hQ) (sig_pos hH),v_mul hP hQ,hOwnP,zero_add,
    v_mul hA hH,hvH1,add_zero,v_mul (pow_pos hp.pos _) (pow_pos hq.pos _),v_qpow hp,v_qpow hq,
    if_pos rfl,if_neg (ne_of_lt hpq),add_zero,v_mul (pow_pos hp.pos _) (pow_pos hq.pos _),
    v_qpow hp,v_qpow hq,if_pos rfl,if_neg (ne_of_lt hpq),add_zero] at h1
  have h2:=congrArg (v q) hDen
  rw [den_v hM (sig_pos hM),hSig,v_mul (Nat.mul_pos hP hQ) (sig_pos hH),v_mul hP hQ,hOwnQ,add_zero,
    v_mul hA hH,hvH2,add_zero,v_mul (pow_pos hp.pos _) (pow_pos hq.pos _),v_qpow hp,v_qpow hq,
    if_neg (ne_of_gt hpq),if_pos rfl,zero_add,v_mul (pow_pos hp.pos _) (pow_pos hq.pos _),
    v_qpow hp,v_qpow hq,if_neg (ne_of_gt hpq),if_pos rfl,zero_add] at h2
  exact ⟨by omega,by omega⟩

/-- Classify target exponents for any exact witness at the canonical
small obstruction with at most one unit of auxiliary credit. -/
theorem one_credit_core {p q d e x y H:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (hp2:p≠2) (hq2:q≠2) (hd:2≤d) (he:3≤e)
    (hBack:∀l,p∣G q l↔d∣l) (hFor:∀l,q∣G p l↔e∣l)
    (hC:v p (G q d)=1) (hD:v q (G p e)=1) (hH:0<H) (hHC:H.Coprime (p*q))
    (hJ:v p (sig H)+v q (sig H)≤1)
    (hDen:Den (p^x*q^y*H)=p^(e-2)*q^(d-1)):
    (v p (sig H)=1 ∧ v q (sig H)=0 ∧ ((x=e∧y=d-1) ∨ (x=e-1∧y=d))) ∨
    (v p (sig H)=0 ∧ v q (sig H)=1 ∧ ((x=e-2∧y=d) ∨ (d=2∧x=e-1∧y=d+1))) :=by
  obtain ⟨hx,hy⟩:=aux_ledger hp hq hpq (by omega :0<e-2) (by omega :0<d-1) hH hHC hDen
  exact CanonicalPairObstruction.canonical hp hq hp2 hq2 hd he hBack hFor hC hD hJ hx hy

theorem no_core_only {p q d e x y:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (hp2:p≠2) (hq2:q≠2) (hd:2≤d) (he:3≤e)
    (hBack:∀l,p∣G q l↔d∣l) (hFor:∀l,q∣G p l↔e∣l)
    (hC:v p (G q d)=1) (hD:v q (G p e)=1):Den (p^x*q^y)≠p^(e-2)*q^(d-1):=by
  intro h
  have hh:=one_credit_core (H:=1) hp hq hpq hp2 hq2 hd he hBack hFor hC hD
    (by decide) (by simp) (by simp [sig,v]) (by simpa using h)
  simp [sig,v] at hh
#print axioms aux_ledger
#print axioms one_credit_core
#print axioms no_core_only
end CanonicalPairWitness
