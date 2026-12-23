import ShallowPairBox
namespace GeneralShallowCore
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 8000000

/-- Elementary valuation linear bound (also in historical PairParityObstruction). -/
theorem val_linear {p n:ℕ} (hp:p.Prime) (hn:0<n):p*v p n≤n:=by
  have hPow:p^v p n≤n:=Nat.le_of_dvd hn ((hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)
  have hLin:∀ k:ℕ,p*k≤p^k:=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      by_cases h:k=0
      · simp [h]
      · have h2:=hp.two_le
        have h3:k+1≤p*k:=by have hh:=Nat.mul_le_mul_right k h2;omega
        calc
          _≤p*(p*k):=Nat.mul_le_mul_left _ h3
          _≤p*p^k:=Nat.mul_le_mul_left _ ih
          _=p^(k+1):=by rw [pow_succ,mul_comm]
  exact (hLin _).trans hPow

theorem extra_linear {p s d L c:ℕ} (hp:p.Prime) (hp3:3≤p) (hs:1<s)
    (hd:0<d) (hL:0<L) (hGate:∀l,p∣G s l↔d∣l) (hC:v p (G s d)=c)
    (hExtra:c<v p (G s L)):d*p*(v p (G s L)-c)≤L:=by
  have hAct:d∣L:=by
    by_contra h
    have hz:v p (G s L)=0:=Nat.factorization_eq_zero_of_not_dvd (fun hh=>h ((hGate _).mp hh))
    omega
  obtain ⟨t,ht⟩:=hAct
  have ht0:0<t:=by by_contra h;rw [show t=0 by omega,mul_zero] at ht;omega
  have hCarry:=UniformOddTowerSize.carry_active hp (by omega) hs hd hL ((hGate d).mpr (dvd_refl _)) ⟨t,ht⟩
  rw [hC,ht,Nat.mul_div_cancel_left t hd] at hCarry
  rw [ht,hCarry,Nat.add_sub_cancel_left,mul_assoc]
  exact Nat.mul_le_mul_left d (val_linear hp ht0)

theorem interval_row {p s d L c:ℕ} (hp:p.Prime) (hp3:3≤p) (hs:1<s)
    (hd:0<d) (hL:0<L) (hCap:L<p*d)
    (hGate:∀l,p∣G s l↔d∣l) (hC:v p (G s d)=c):
    v p (G s L)=if d∣L then c else 0:=by
  by_cases h:d∣L
  · rw [if_pos h,UniformOddTowerSize.carry_active hp (by omega) hs hd hL ((hGate d).mpr (dvd_refl _)) h,hC]
    obtain ⟨t,ht⟩:=h
    have ht0:0<t:=by by_contra! hh;rw [show t=0 by omega,mul_zero] at ht;omega
    have htP:t<p:=by
      by_contra! hh
      have h3:=Nat.mul_le_mul_left d hh
      rw [mul_comm d p,←ht] at h3
      omega
    have hz:v p t=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt ht0 htP)
    rw [ht,Nat.mul_div_cancel_left t hd,hz,add_zero]
  · rw [if_neg h]
    exact Nat.factorization_eq_zero_of_not_dvd (fun hh=>h ((hGate _).mp hh))

/-- Arbitrary target exponents and auxiliary credit before the first
prime-divisible return multipliers: higher intrinsic jumps cannot occur.
One can use the full p*d-2 and q*e-2 length ceilings. -/
theorem base_only {p q a b d e c f x y j k:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hp3:3≤p) (hq3:3≤q) (hd:2≤d) (he:2≤e)
    (hc:0<c) (hf:0<f)
    (hA:a+1+c+j+2≤q*e) (hB:b+1+f+k+2≤p*d)
    (hBack:∀l,p∣G q l↔d∣l) (hFor:∀l,q∣G p l↔e∣l)
    (hC:v p (G q d)=c) (hF:v q (G p e)=f)
    (hx:x=a+v p (G q (y+1))+j) (hy:y=b+v q (G p (x+1))+k):
    (v p (G q (y+1))=0∨v p (G q (y+1))=c) ∧
    (v q (G p (x+1))=0∨v q (G p (x+1))=f) ∧ x+1<q*e ∧ y+1<p*d:=by
  let u:=v p (G q (y+1))
  let w:=v q (G p (x+1))
  change x=a+u+j at hx
  change y=b+w+k at hy
  have hU:c<u→p*d*(u-c)≤y+1:=by
    intro hu
    have hh:=extra_linear hp hp3 hq.one_lt (by omega :0<d)
      (by omega :0<y+1) hBack hC hu
    rw [mul_comm d p] at hh
    exact hh
  have hW:f<w→q*e*(w-f)≤x+1:=by
    intro hw
    have hh:=extra_linear hq hq3 hp.one_lt (by omega :0<e)
      (by omega :0<x+1) hFor hF hw
    rw [mul_comm e q] at hh
    exact hh
  have h1:c<u→f<w:=by
    intro hu
    have h:=hU hu
    have h2:=Nat.le_mul_of_pos_right (p*d) (show 0<u-c by omega)
    omega
  have h2:f<w→c<u:=by
    intro hw
    have h:=hW hw
    have h3:=Nat.le_mul_of_pos_right (q*e) (show 0<w-f by omega)
    omega
  have hCap:u≤c∧w≤f:=by
    by_contra h
    have hu:c<u:=by
      by_contra! hn
      have hw:w≤f:=by by_contra! hh;exact (not_lt_of_ge hn) (h2 hh)
      exact h ⟨hn,hw⟩
    have hw:f<w:=h1 hu
    let U:=u-c
    let W:=w-f
    have hU1:0<U:=by unfold U;omega
    have hW1:0<W:=by unfold W;omega
    have hI:p*d*U+2≤p*d+W:=by have hh:=hU hu;unfold U W;omega
    have hJ:q*e*W+2≤q*e+U:=by have hh:=hW hw;unfold U W;omega
    have hPD:1≤p*d:=Nat.mul_pos hp.pos (by omega)
    have hQE:1≤q*e:=Nat.mul_pos hq.pos (by omega)
    have hI' : U+1≤W:=by
      have hh:=Nat.mul_le_mul_right (U-1) hPD
      have heq:p*d*U=p*d+p*d*(U-1):=by
        calc
          _=p*d*(1+(U-1)):=by congr 1;omega
          _=_:=by rw [mul_add,mul_one]
      rw [heq] at hI
      simp only [one_mul] at hh
      omega
    have hJ' : W+1≤U:=by
      have hh:=Nat.mul_le_mul_right (W-1) hQE
      have heq:q*e*W=q*e+q*e*(W-1):=by
        calc
          _=q*e*(1+(W-1)):=by congr 1;omega
          _=_:=by rw [mul_add,mul_one]
      rw [heq] at hJ
      simp only [one_mul] at hh
      omega
    omega
  obtain ⟨hUp,_⟩:=GeneralCanonicalCore.row_is_base hp hp3 hq.one_lt (by omega :0<d)
    (by omega :0<y+1) hBack hC hCap.1 hc
  obtain ⟨hWp,_⟩:=GeneralCanonicalCore.row_is_base hq hq3 hp.one_lt (by omega :0<e)
    (by omega :0<x+1) hFor hF hCap.2 hf
  exact ⟨hUp,hWp,by omega,by omega⟩

/-- Complete bounded-core solvability test: four Boolean gate modes. -/
theorem four_modes {p q a b d e c f j k:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hp3:3≤p) (hq3:3≤q) (hd:2≤d) (he:2≤e)
    (hc:0<c) (hf:0<f)
    (hA:a+1+c+j+2≤q*e) (hB:b+1+f+k+2≤p*d)
    (hBack:∀l,p∣G q l↔d∣l) (hFor:∀l,q∣G p l↔e∣l)
    (hC:v p (G q d)=c) (hF:v q (G p e)=f):
    (∃ x y:ℕ,x=a+v p (G q (y+1))+j ∧ y=b+v q (G p (x+1))+k) ↔
      (¬d∣b+k+1 ∧ ¬e∣a+j+1) ∨
      (d∣b+k+1 ∧ ¬e∣a+c+j+1) ∨
      (¬d∣b+f+k+1 ∧ e∣a+j+1) ∨
      (d∣b+f+k+1 ∧ e∣a+c+j+1):=by
  constructor
  · rintro ⟨x,y,hx,hy⟩
    obtain ⟨hU,hW,hX,hY⟩:=base_only hp hq hp3 hq3 hd he hc hf hA hB hBack hFor hC hF hx hy
    have hpR:=interval_row hp hp3 hq.one_lt (by omega :0<d) (by omega :0<y+1) hY hBack hC
    have hqR:=interval_row hq hq3 hp.one_lt (by omega :0<e) (by omega :0<x+1) hX hFor hF
    have hDU:(d∣y+1)↔v p (G q (y+1))=c:=by
      by_cases h:d∣y+1
      · rw [if_pos h] at hpR;simp [h,hpR]
      · rw [if_neg h] at hpR;simp [h,hpR,Ne.symm hc.ne']
    have hEW:(e∣x+1)↔v q (G p (x+1))=f:=by
      by_cases h:e∣x+1
      · rw [if_pos h] at hqR;simp [h,hqR]
      · rw [if_neg h] at hqR;simp [h,hqR,Ne.symm hf.ne']
    rcases hU with hu|hu <;> rcases hW with hw|hw <;> rw [hu] at hx hDU <;> rw [hw] at hy hEW
    all_goals
      try simp only [add_zero] at hx hy
      rw [hy] at hDU
      rw [hx] at hEW
    · left;exact ⟨fun h=>hc.ne' (hDU.mp h).symm,fun h=>hf.ne' (hEW.mp h).symm⟩
    · right;right;left;exact ⟨fun h=>hc.ne' (hDU.mp h).symm,hEW.mpr rfl⟩
    · right;left;exact ⟨hDU.mpr rfl,fun h=>hf.ne' (hEW.mp h).symm⟩
    · right;right;right;exact ⟨hDU.mpr rfl,hEW.mpr rfl⟩
  · intro h
    have construct (u w:ℕ) (hu:u=0∨u=c) (hw:w=0∨w=f)
        (hU:(d∣b+w+k+1)↔u=c) (hW:(e∣a+u+j+1)↔w=f):
        ∃ x y:ℕ,x=a+v p (G q (y+1))+j ∧ y=b+v q (G p (x+1))+k:=by
      let x:=a+u+j
      let y:=b+w+k
      have hX:x+1<q*e:=by unfold x;omega
      have hY:y+1<p*d:=by unfold y;omega
      have hpR:=interval_row hp hp3 hq.one_lt (by omega :0<d) (by omega :0<y+1) hY hBack hC
      have hqR:=interval_row hq hq3 hp.one_lt (by omega :0<e) (by omega :0<x+1) hX hFor hF
      have hpEq:v p (G q (y+1))=u:=by
        rcases hu with h|h
        · have hn:¬d∣y+1:=fun hh=>hc.ne' (by have h' := hU.mp hh;omega)
          rw [if_neg hn] at hpR;omega
        · rw [if_pos (hU.mpr h)] at hpR;omega
      have hqEq:v q (G p (x+1))=w:=by
        rcases hw with h|h
        · have hn:¬e∣x+1:=fun hh=>hf.ne' (by have h' := hW.mp hh;omega)
          rw [if_neg hn] at hqR;omega
        · rw [if_pos (hW.mpr h)] at hqR;omega
      exact ⟨x,y,by unfold x;omega,by unfold y;omega⟩
    rcases h with h|h|h|h
    · exact construct 0 0 (Or.inl rfl) (Or.inl rfl) (by simp [h.1,Ne.symm hc.ne']) (by simp [h.2,Ne.symm hf.ne'])
    · exact construct c 0 (Or.inr rfl) (Or.inl rfl) (by simp [h.1]) (by simp [h.2,Ne.symm hf.ne'])
    · exact construct 0 f (Or.inl rfl) (Or.inr rfl) (by simp [h.1,Ne.symm hc.ne']) (by simp [h.2])
    · exact construct c f (Or.inr rfl) (Or.inr rfl) (by simp [h.1]) (by simp [h.2])
#print axioms base_only
#print axioms four_modes
end GeneralShallowCore
