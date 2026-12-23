import GeneralCanonicalCore
namespace CanonicalCreditRectangle
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 8000000

theorem dvd_interval {d t:ℕ} (hd:0<d) (ht:t≤d):
    d∣t ↔ t=0∨t=d:=by
  constructor
  · intro h
    by_cases hz:t=0
    · exact Or.inl hz
    · exact Or.inr (le_antisymm ht (Nat.le_of_dvd (by omega) h))
  · rintro (rfl|rfl) <;> simp

theorem dvd_middle {e c j:ℕ} (hc:0<c) (hce:c<e) (hj:j≤e):
    e∣e-c+j ↔ j=c:=by
  constructor
  · rintro ⟨t,ht⟩
    have ht0:0<t:=by by_contra! h;rw [show t=0 by omega,mul_zero] at ht;omega
    have ht2:t<2:=by
      by_contra! h
      have h2:=Nat.mul_le_mul_left e h
      omega
    have heq:t=1:=by omega
    rw [heq,mul_one] at ht
    omega
  · intro hh
    subst j
    rw [Nat.sub_add_cancel (by omega :c≤e)]

/-- All four intrinsic modes and all admissible rectangle credits. -/
theorem modes {c f d e u w j k:ℕ}
    (hc:0<c) (hce:c<e) (hf:0<f) (hfd:f<d)
    (hj:j≤e) (hk:f+k≤d)
    (hu:u=0∨u=c) (hw:w=0∨w=f)
    (hU:u=c↔d∣w+k) (hW:w=f↔e∣e-c+u+j):
    (u=0∧w=0∧0<k∧j≠c) ∨
    (u=c∧w=0∧k=0∧0<j∧j<e) ∨
    (u=0∧w=f∧f+k<d∧j=c) ∨
    (u=c∧w=f∧f+k=d∧(j=0∨j=e)):=by
  rcases hu with hu|hu <;> rcases hw with hw|hw
  · left
    simp only [hu,hw,zero_add,add_zero] at hU hW
    have hN:¬d∣k:=fun h=>hc.ne' (hU.mpr h).symm
    have hF:¬e∣e-c+j:=fun h=>hf.ne' (hW.mpr h).symm
    exact ⟨hu,hw,by by_contra! h;rw [show k=0 by omega] at hN;exact hN (dvd_zero _),
      fun hh=>hF ((dvd_middle hc hce hj).mpr hh)⟩
  · right;right;left
    simp only [hu,hw,add_zero] at hU hW
    have hN:¬d∣f+k:=fun h=>hc.ne' (hU.mpr h).symm
    have hJ: j=c:=(dvd_middle hc hce hj).mp (hW.mp True.intro)
    refine ⟨hu,hw,?_ ,hJ⟩
    by_contra! h
    exact hN (by rw [show f+k=d by omega])
  · right;left
    simp only [hu,hw,zero_add,Nat.sub_add_cancel hce.le] at hU hW
    have hN:¬e∣e+j:=fun h=>hf.ne' (hW.mpr h).symm
    have hK:k=0:=by
      have hh:=(dvd_interval (by omega :0<d) (by omega :k≤d)).mp (hU.mp True.intro)
      omega
    have hJ:¬e∣j:=by
      intro h
      exact hN (Nat.dvd_add (dvd_refl _) h)
    have hh:¬(j=0∨j=e):=fun h=>hJ ((dvd_interval (by omega :0<e) hj).mpr h)
    exact ⟨hu,hw,hK,by omega,by omega⟩
  · right;right;right
    simp only [hu,hw,Nat.sub_add_cancel hce.le] at hU hW
    have hK:=(dvd_interval (by omega :0<d) hk).mp (hU.mp True.intro)
    have hJ:=(dvd_interval (by omega :0<e) hj).mp (show e∣j by simpa using Nat.dvd_sub ((hW.mp True.intro)) (dvd_refl e))
    exact ⟨hu,hw,by omega,by simpa using hJ⟩

/-- An active gate in the first two return lengths has exactly the
base carry for an odd receiver. -/
theorem short_row {p s d L c:ℕ} (hp:p.Prime) (hp3:3≤p) (hs:1<s)
    (hd:0<d) (hL:0<L) (hCap:L≤2*d)
    (hGate:∀l,p∣G s l↔d∣l) (hC:v p (G s d)=c):
    v p (G s L)=if d∣L then c else 0:=by
  by_cases h:d∣L
  · rw [if_pos h,UniformOddTowerSize.carry_active hp (by omega) hs hd hL ((hGate d).mpr (dvd_refl _)) h,hC]
    obtain ⟨t,ht⟩:=h
    have ht0:0<t:=by by_contra! hh;rw [show t=0 by omega,mul_zero] at ht;omega
    have ht2:t≤2:=by
      by_contra! hh
      have h3:=Nat.mul_le_mul_left d hh
      have h4:d*3=2*d+d:=by ring
      omega
    rw [ht,Nat.mul_div_cancel_left t hd]
    have hVal:v p t=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt ht0 (by omega))
    rw [hVal,add_zero]
  · rw [if_neg h]
    exact Nat.factorization_eq_zero_of_not_dvd (fun hh=>h ((hGate _).mp hh))

/-- Exact target-core solvability over the entire auxiliary rectangle.
Three and only three credit vectors are impossible at the ledger level.
A core on this list still requires actual funded auxiliaries. -/
theorem exact_rectangle {p q d e c f j k:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hp3:3≤p) (hq3:3≤q) (hd:2≤d) (he:2≤e)
    (hc:0<c) (hce:c+1<e) (hf:0<f) (hfd:f<d)
    (hj:j≤e) (hk:f+k≤d)
    (hBack:∀l,p∣G q l↔d∣l) (hFor:∀l,q∣G p l↔e∣l)
    (hC:v p (G q d)=c) (hF:v q (G p e)=f):
    (∃x y:ℕ,x=e-c-1+v p (G q (y+1))+j ∧ y=d-1+v q (G p (x+1))+k) ↔
      ¬(j=0∧k=0) ∧ ¬(j=e∧k=0) ∧ ¬(j=c∧f+k=d):=by
  constructor
  · rintro ⟨x,y,hx,hy⟩
    obtain ⟨hu,hw,hU,hW⟩:=GeneralCanonicalCore.base_only hp hq hp3 hq3 hd he hc hce hf hj hk
      hBack hFor hC hF rfl rfl hx hy
    have h:=modes hc (by omega :c<e) hf hfd hj hk hu hw hU hW
    rcases h with h|h|h|h <;> omega
  · intro h
    have construct (u w:ℕ) (hu:u=0∨u=c) (hw:w=0∨w=f)
        (hU:u=c↔d∣w+k) (hW:w=f↔e∣e-c+u+j):
        ∃x y:ℕ,x=e-c-1+v p (G q (y+1))+j ∧ y=d-1+v q (G p (x+1))+k:=by
      let x:=e-c-1+u+j
      let y:=d-1+w+k
      have hX:x+1=e-c+u+j:=by unfold x;omega
      have hY:y+1=d+(w+k):=by unfold y;omega
      have hYcap:y+1≤2*d:=by rw [hY];omega
      have hXcap:x+1≤2*e:=by rw [hX];omega
      have hpRow:=short_row hp hp3 hq.one_lt (by omega :0<d) (by omega :0<y+1) hYcap hBack hC
      have hqRow:=short_row hq hq3 hp.one_lt (by omega :0<e) (by omega :0<x+1) hXcap hFor hF
      have hUD:u=c↔d∣y+1:=by rw [hY,Nat.dvd_add_self_left];exact hU
      have hWD:w=f↔e∣x+1:=by rw [hX];exact hW
      have hpEq:v p (G q (y+1))=u:=by
        rcases hu with h|h
        · have hn:¬d∣y+1:=fun hh=>hc.ne' (by have h' := hUD.mpr hh;omega)
          rw [if_neg hn] at hpRow
          omega
        · rw [if_pos (hUD.mp h)] at hpRow;omega
      have hqEq:v q (G p (x+1))=w:=by
        rcases hw with h|h
        · have hn:¬e∣x+1:=fun hh=>hf.ne' (by have h' := hWD.mpr hh;omega)
          rw [if_neg hn] at hqRow
          omega
        · rw [if_pos (hWD.mp h)] at hqRow;omega
      exact ⟨x,y,by unfold x;omega,by unfold y;omega⟩
    by_cases hk0:k=0
    · have hj0:0<j:=by omega
      have hjE:j<e:=by omega
      apply construct c 0 (Or.inr rfl) (Or.inl rfl)
      · simp [hk0]
      · rw [Nat.sub_add_cancel (by omega :c≤e),Nat.dvd_add_self_left]
        have hN:=Nat.not_dvd_of_pos_of_lt hj0 hjE
        simp [Ne.symm hf.ne',hN]
    · by_cases hjc:j=c
      · have hK:f+k<d:=by omega
        apply construct 0 f (Or.inl rfl) (Or.inr rfl)
        · have hN:=Nat.not_dvd_of_pos_of_lt (by omega :0<f+k) hK
          simp [Ne.symm hc.ne',hN]
        · simp [hjc,Nat.sub_add_cancel (by omega :c≤e)]
      · apply construct 0 0 (Or.inl rfl) (Or.inl rfl)
        · have hN:=Nat.not_dvd_of_pos_of_lt (by omega :0<k) (by omega :k<d)
          simp [Ne.symm hc.ne',hN]
        · have hN:¬e∣e-c+j:=fun hh=>hjc ((dvd_middle hc (by omega) hj).mp hh)
          simp [Ne.symm hf.ne',hN]
#print axioms modes
#print axioms short_row
#print axioms exact_rectangle
end CanonicalCreditRectangle
