import CanonicalCreditRectangle
namespace ShallowPairBox
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 8000000

/-- The actual two-row denominator follows from the exact valuation
equations; the numerator may contain arbitrary other primes. -/
theorem ledger_to_den {p q a b x y:ℕ} (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (hx:x=a+v p (G q (y+1))) (hy:y=b+v q (G p (x+1))):
    Den (p^x*q^y)=p^a*q^b:=by
  have hM:0<p^x*q^y:=Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hN:0<p^a*q^b:=Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hP:0<G p (x+1):=Gpos _ _ (by omega)
  have hQ:0<G q (y+1):=Gpos _ _ (by omega)
  have hSig:sig (p^x*q^y)=G p (x+1)*G q (y+1):=by
    rw [sigmul (((Nat.coprime_primes hp hq).mpr hne).pow_left x |>.pow_right y),gpow hp,gpow hq]
  have hOwnP:v p (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hp.one_lt (by omega))
  have hOwnQ:v q (G q (y+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hq.one_lt (by omega))
  apply Nat.eq_of_factorization_eq (den_pos (U:=sig (p^x*q^y)) hM).ne' hN.ne'
  intro r
  change v r (Den (p^x*q^y))=v r (p^a*q^b)
  rw [den_v hM (sig_pos hM),hSig,v_mul hP hQ,v_mul (pow_pos hp.pos _) (pow_pos hq.pos _),
    v_mul (pow_pos hp.pos _) (pow_pos hq.pos _),v_qpow hp,v_qpow hq,v_qpow hp,v_qpow hq]
  by_cases h:r=p
  · subst r
    rw [if_pos rfl,if_neg hne,if_pos rfl,if_neg hne,hOwnP]
    omega
  by_cases h':r=q
  · subst r
    rw [if_neg hne.symm,if_pos rfl,if_neg hne.symm,if_pos rfl,hOwnQ]
    omega
  · simp [h,h']

/-- Within the first cross-gate box, all target-only failures are
exactly the two canonical obstructions. This handles arbitrary
positive base charges smaller than their opposite gate lengths. -/
theorem first_box {p q a b d e c f:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p<q) (hp3:3≤p) (hq3:3≤q)
    (hd:2≤d) (he:2≤e) (hc:0<c) (hce:c<e) (hf:0<f) (hfd:f<d)
    (ha:0<a) (hb:0<b) (hA:a+1≤e) (hB:b+1≤d)
    (hBack:∀l,p∣G q l↔d∣l) (hFor:∀l,q∣G p l↔e∣l)
    (hC:v p (G q d)=c) (hF:v q (G p e)=f):
    (∃ x y:ℕ,Den (p^x*q^y)=p^a*q^b) ↔
      ¬(a+c+1=e∧b+1=d) ∧ ¬(a+1=e∧b+f+1=d):=by
  constructor
  · rintro ⟨x,y,hD⟩
    have hLedger:=CanonicalPairWitness.aux_ledger (H:=1) hp hq hpq ha hb (by decide) (by simp)
      (by simpa using hD)
    have hV (r:ℕ):v r 1=0:=by simp [v]
    simp [sig,hV] at hLedger
    constructor
    · rintro ⟨h1,h2⟩
      have hcE:c+1<e:=by omega
      have hh:=(CanonicalCreditRectangle.exact_rectangle (j:=0) (k:=0) hp hq hp3 hq3 hd he hc hcE hf hfd
        (by omega) (by omega) hBack hFor hC hF).mp
          ⟨x,y,by omega,by omega⟩
      omega
    · rintro ⟨h1,h2⟩
      have hfD:f+1<d:=by omega
      have hh:=(CanonicalCreditRectangle.exact_rectangle (j:=0) (k:=0) (p:=q) (q:=p) (d:=e) (e:=d)
        hq hp hq3 hp3 he hd hf hfD hc hce (by omega) (by omega) hFor hBack hF hC).mp
          ⟨y,x,by omega,by omega⟩
      omega
  · intro h
    have hne:p≠q:=ne_of_lt hpq
    by_cases hBd:b+1=d
    · have hMid:a+c+1≠e:=by omega
      have hL:0<a+c+1:=by omega
      have hCap:a+c+1≤2*e:=by omega
      have hNo:¬e∣a+c+1:=by
        rintro ⟨t,ht⟩
        have ht0:0<t:=by by_contra! hn;rw [show t=0 by omega,mul_zero] at ht;omega
        have ht1:t≤1:=by
          by_contra! hn
          have hh:=Nat.mul_le_mul_left e hn
          omega
        rw [show t=1 by omega,mul_one] at ht
        exact hMid ht
      have hQ:=CanonicalCreditRectangle.short_row hq hq3 hp.one_lt (by omega :0<e) hL hCap hFor hF
      rw [if_neg hNo] at hQ
      refine ⟨a+c,b,ledger_to_den hp hq hne ?_ ?_⟩
      · rw [hBd,hC]
      · rw [hQ,add_zero]
    · by_cases hAe:a+1=e
      · have hMid:b+f+1≠d:=by omega
        have hL:0<b+f+1:=by omega
        have hCap:b+f+1≤2*d:=by omega
        have hNo:¬d∣b+f+1:=by
          rintro ⟨t,ht⟩
          have ht0:0<t:=by by_contra! hn;rw [show t=0 by omega,mul_zero] at ht;omega
          have ht1:t≤1:=by
            by_contra! hn
            have hh:=Nat.mul_le_mul_left d hn
            omega
          rw [show t=1 by omega,mul_one] at ht
          exact hMid ht
        have hP:=CanonicalCreditRectangle.short_row hp hp3 hq.one_lt (by omega :0<d) hL hCap hBack hC
        rw [if_neg hNo] at hP
        refine ⟨a,b+f,ledger_to_den hp hq hne ?_ ?_⟩
        · rw [hP,add_zero]
        · rw [hAe,hF]
      · have hPL:¬d∣b+1:=Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        have hQL:¬e∣a+1:=Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        have hzP:v p (G q (b+1))=0:=Nat.factorization_eq_zero_of_not_dvd (fun hh=>hPL ((hBack _).mp hh))
        have hzQ:v q (G p (a+1))=0:=Nat.factorization_eq_zero_of_not_dvd (fun hh=>hQL ((hFor _).mp hh))
        exact ⟨a,b,ledger_to_den hp hq hne (by omega) (by omega)⟩

#print axioms ledger_to_den
#print axioms first_box
end ShallowPairBox
