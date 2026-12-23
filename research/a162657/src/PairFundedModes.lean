import WidePairBox
namespace PairFundedModes
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 9000000

/-- Exact funded ledger for an arbitrary auxiliary integer, not only
a squarefree forest or a preselected bank. -/
theorem funded_ledger {p q a b x y H:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (ha:0<a) (hb:0<b) (hH:0<H) (hHC:H.Coprime (p*q)):
    Den (p^x*q^y*H)=p^a*q^b ↔
    x=a+v p (G q (y+1))+v p (sig H) ∧
    y=b+v q (G p (x+1))+v q (sig H) ∧
    Den H∣G p (x+1)*G q (y+1):=by
  have hpH:p.Coprime H:=(hHC.coprime_dvd_right (dvd_mul_right p q)).symm
  have hqH:q.Coprime H:=(hHC.coprime_dvd_right (dvd_mul_left q p)).symm
  have hpqC:p.Coprime q:=(Nat.coprime_primes hp hq).mpr (ne_of_lt hpq)
  have hM:0<p^x*q^y*H:=Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH
  have hN:0<p^a*q^b:=Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hP:0<G p (x+1):=Gpos _ _ (by omega)
  have hQ:0<G q (y+1):=Gpos _ _ (by omega)
  have hF:0<G p (x+1)*G q (y+1):=Nat.mul_pos hP hQ
  have hSig:sig (p^x*q^y*H)=G p (x+1)*G q (y+1)*sig H:=by
    rw [sigmul ((hpH.pow_left x).mul_left (hqH.pow_left y)),
      sigmul ((hpqC.pow_left _).pow_right _),gpow hp,gpow hq]
  have hOwnP:v p (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hp.one_lt (by omega))
  have hOwnQ:v q (G q (y+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hq.one_lt (by omega))
  have hPH:v p H=0:=Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hpH)
  have hQH:v q H=0:=Nat.factorization_eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp hqH)
  have hVal (r:ℕ):v r (Den (p^x*q^y*H))=
      (if r=p then x else 0)+(if r=q then y else 0)+v r H-
        (v r (G p (x+1))+v r (G q (y+1))+v r (sig H)):=by
    rw [den_v hM (sig_pos hM),hSig,v_mul hF (sig_pos hH),v_mul hP hQ,
      v_mul (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH,
      v_mul (pow_pos hp.pos _) (pow_pos hq.pos _),v_qpow hp,v_qpow hq]
  constructor
  · intro hD
    obtain ⟨hx,hy⟩:=CanonicalPairWitness.aux_ledger hp hq hpq ha hb hH hHC hD
    refine ⟨hx,hy,?_⟩
    apply (Nat.factorization_le_iff_dvd (den_pos (U:=sig H) hH).ne' hF.ne').mp
    intro r
    change v r (Den H)≤v r (G p (x+1)*G q (y+1))
    rw [den_v hH (sig_pos hH),v_mul hP hQ]
    by_cases h:r=p
    · subst r;rw [hPH];simp
    by_cases h':r=q
    · subst r;rw [hQH];simp
    have hh:=hVal r
    rw [hD,v_mul (pow_pos hp.pos _) (pow_pos hq.pos _),v_qpow hp,v_qpow hq] at hh
    simp only [if_neg h,if_neg h',zero_add] at hh
    omega
  · rintro ⟨hx,hy,hPay⟩
    have hFac:∀r,v r (Den H)≤v r (G p (x+1)*G q (y+1)):=
      (Nat.factorization_le_iff_dvd (den_pos (U:=sig H) hH).ne' hF.ne').mpr hPay
    apply Nat.eq_of_factorization_eq (den_pos (U:=sig (p^x*q^y*H)) hM).ne' hN.ne'
    intro r
    change v r (Den (p^x*q^y*H))=v r (p^a*q^b)
    rw [hVal,v_mul (pow_pos hp.pos _) (pow_pos hq.pos _),v_qpow hp,v_qpow hq]
    by_cases h:r=p
    · subst r
      rw [if_pos rfl,if_neg (ne_of_lt hpq),if_pos rfl,if_neg (ne_of_lt hpq),hOwnP,hPH]
      omega
    by_cases h':r=q
    · subst r
      rw [if_neg (ne_of_gt hpq),if_pos rfl,if_neg (ne_of_gt hpq),if_pos rfl,hOwnQ,hQH]
      omega
    have hh:=hFac r
    rw [den_v hH (sig_pos hH),v_mul hP hQ] at hh
    simp only [if_neg h,if_neg h',zero_add]
    omega

/-- For fixed H in the first-jump box, the exact witness search reduces
to four target-core candidates and one ordinary divisibility check on
each. This includes powered and cyclic auxiliaries of arbitrary size. -/
theorem funded_four_modes {p q a b d e c f H:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p<q) (hp3:3≤p) (hq3:3≤q) (hd:2≤d) (he:2≤e)
    (hc:0<c) (hf:0<f) (ha:0<a) (hb:0<b)
    (hH:0<H) (hHC:H.Coprime (p*q))
    (hA:a+1+c+v p (sig H)+2≤q*e) (hB:b+1+f+v q (sig H)+2≤p*d)
    (hBack:∀l,p∣G q l↔d∣l) (hFor:∀l,q∣G p l↔e∣l)
    (hC:v p (G q d)=c) (hF:v q (G p e)=f):
    (∃x y:ℕ,Den (p^x*q^y*H)=p^a*q^b) ↔
    ∃u w:ℕ,(u=0∨u=c) ∧ (w=0∨w=f) ∧
      (d∣b+w+v q (sig H)+1↔u=c) ∧
      (e∣a+u+v p (sig H)+1↔w=f) ∧
      Den H∣G p (a+u+v p (sig H)+1)*G q (b+w+v q (sig H)+1):=by
  constructor
  · rintro ⟨x,y,hD⟩
    obtain ⟨hx,hy,hPay⟩:=(funded_ledger hp hq hpq ha hb hH hHC).mp hD
    let u:=v p (G q (y+1))
    let w:=v q (G p (x+1))
    obtain ⟨hU,hW,hX,hY⟩:=GeneralShallowCore.base_only hp hq hp3 hq3 hd he hc hf hA hB hBack hFor hC hF hx hy
    have hDU:(d∣y+1)↔u=c:=(GeneralCanonicalCore.row_is_base hp hp3 hq.one_lt (by omega :0<d) (by omega :0<y+1)
      hBack hC (by omega) hc).2.symm
    have hEW:(e∣x+1)↔w=f:=(GeneralCanonicalCore.row_is_base hq hq3 hp.one_lt (by omega :0<e) (by omega :0<x+1)
      hFor hF (by omega) hf).2.symm
    change x=a+u+v p (sig H) at hx
    change y=b+w+v q (sig H) at hy
    rw [hy] at hDU
    rw [hx] at hEW
    rw [hx,hy] at hPay
    exact ⟨u,w,hU,hW,hDU,hEW,hPay⟩
  · rintro ⟨u,w,hU,hW,hDU,hEW,hPay⟩
    let x:=a+u+v p (sig H)
    let y:=b+w+v q (sig H)
    have hX:x+1<q*e:=by unfold x;omega
    have hY:y+1<p*d:=by unfold y;omega
    have hpR:=GeneralShallowCore.interval_row hp hp3 hq.one_lt (by omega :0<d) (by omega :0<y+1) hY hBack hC
    have hqR:=GeneralShallowCore.interval_row hq hq3 hp.one_lt (by omega :0<e) (by omega :0<x+1) hX hFor hF
    have hpEq:v p (G q (y+1))=u:=by
      rcases hU with h|h
      · have hn:¬d∣y+1:=fun hh=>hc.ne' (by have h' := hDU.mp hh;omega)
        rw [if_neg hn] at hpR;omega
      · rw [if_pos (hDU.mpr h)] at hpR;omega
    have hqEq:v q (G p (x+1))=w:=by
      rcases hW with h|h
      · have hn:¬e∣x+1:=fun hh=>hf.ne' (by have h' := hEW.mp hh;omega)
        rw [if_neg hn] at hqR;omega
      · rw [if_pos (hEW.mpr h)] at hqR;omega
    exact ⟨x,y,(funded_ledger hp hq hpq ha hb hH hHC).mpr ⟨by unfold x;omega,by unfold y;omega,hPay⟩⟩
#print axioms funded_ledger
#print axioms funded_four_modes
end PairFundedModes
