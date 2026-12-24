import MarkedPhi
namespace LB
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Arbitrary nonnegative penalties for designated keys lying below
the selected rank. Weights may encode repeated markers. -/
noncomputable def familyPhi (P:SPO α) (i:ℕ) (w:α→ℕ) : ℤ :=
  Phi P i + ∑ m, ((2:ℤ)^(w m)-1)*markedPhi P i m

def familyCharge (w:α→ℕ) (f:α→ℕ) (e:α) : ℕ :=
  ∑ m, if f m<f e then w m else 0

lemma pow_sub_one_nonneg (a:ℕ) : 0≤(2:ℤ)^a-1 := by
  have h:(1:ℤ)≤2^a:=one_le_pow₀ (by norm_num)
  omega

lemma pow_family_bound {β : Type*} [DecidableEq β] (s:Finset β) (w:β→ℕ) :
    (1:ℤ)+∑ x∈s, ((2:ℤ)^(w x)-1) ≤ (2:ℤ)^(∑ x∈s,w x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,pow_add]
    let A:ℤ := 2^(w a)
    let B:ℤ := 2^(∑ x∈s,w x)
    change 1+(A-1+∑ x∈s,((2:ℤ)^(w x)-1))≤A*B
    change 1+∑ x∈s,((2:ℤ)^(w x)-1)≤B at ih
    have hA:0≤A-1:=pow_sub_one_nonneg _
    have hB:0≤B-1:=pow_sub_one_nonneg _
    have h := mul_nonneg hA hB
    have heq : (A-1)*(B-1)=A*B-A-B+1 := by ring
    rw [heq] at h
    omega

theorem familyPhi_local (P:SPO α) {i:ℕ} (hi:1≤i) (hin:i≤Fintype.card α)
    (x y:α) (w:α→ℕ) (hne:x≠y) (hxy:¬P.lt x y) (hyx:¬P.lt y x) :
    familyPhi P i w ≤ familyPhi (P.add x y) i w+familyPhi (P.add y x) i w := by
  have hp:=local_ineq hi hin hne hxy hyx
  have hm : ∑ m:α, ((2:ℤ)^(w m)-1)*markedPhi P i m ≤
      ∑ m:α, ((2:ℤ)^(w m)-1)*(markedPhi (P.add x y) i m+markedPhi (P.add y x) i m) :=
    Finset.sum_le_sum fun m _=>mul_le_mul_of_nonneg_left
      (markedPhi_local P hi hin x y m hne hxy hyx) (pow_sub_one_nonneg _)
  simp only [mul_add,Finset.sum_add_distrib] at hm
  unfold familyPhi
  omega

lemma markedPhi_leaf_le_indicator (P:SPO α) {i:ℕ} (hi:1≤i) (hin:i≤Fintype.card α)
    (m e:α) (h:Correct P i (.leaf e)) (f:α→ℕ) (hf:IsLinExt P f) :
    markedPhi P i m ≤ (if f m<f e then 1 else 0) := by
  by_cases hlt:f m<f e
  · simp [hlt,markedPhi_le_one_of_leaf P hi hin m e h]
  · have hn:¬P.lt m e:=fun h=>hlt (hf.2 m e h)
    have hz:∀ g, IsLinExt P g → ¬g m<g e := by
      intro g hg
      by_cases he:m=e
      · simp [he]
      · rcases (solved_of_correct_leaf h).1 m he with hm|hm
        · exact False.elim (hn hm)
        · exact not_lt_of_ge (Nat.le_of_lt (hg.2 e m hm))
    have hzero:=markedPhi_eq_zero_of_no_markedC P hi hin m (no_markedC_of_leaf_zero P m e h hz)
    simp [hzero,hlt]

theorem familyPhi_le_two_pow_of_cost (P:SPO α) {i:ℕ} (hi:1≤i) (hin:i≤Fintype.card α)
    (w:α→ℕ) (T:CTree α) (hT:Correct P i T) (d:ℕ)
    (hd:∀ f, IsLinExt P f → T.pathLen f+familyCharge w f (T.eval f)≤d) :
    familyPhi P i w ≤ 2^d := by
  classical
  induction T generalizing P d with
  | leaf e =>
    obtain ⟨f,hf⟩:=exists_linExt P
    let u:α→ℕ:=fun m=>if f m<f e then w m else 0
    have heq:(∑ m,u m)=familyCharge w f e := by
      unfold familyCharge
      refine Finset.sum_congr rfl fun m _=>?_
      by_cases hh:f m<f e <;> simp [u,hh]
    have hu: ∑ m,u m ≤ d := by
      rw [heq]
      simpa only [CTree.pathLen,CTree.eval,zero_add] using hd f hf
    have hsum : ∑ m:α, ((2:ℤ)^(w m)-1)*markedPhi P i m ≤
        ∑ m:α, ((2:ℤ)^(u m)-1) := by
      refine Finset.sum_le_sum fun m _=>?_
      have h:=mul_le_mul_of_nonneg_left (markedPhi_leaf_le_indicator P hi hin m e hT f hf) (pow_sub_one_nonneg (w m))
      by_cases hlt:f m<f e
      · simpa [u,hlt] using h
      · simpa [u,hlt] using h
    have hp:=pow_family_bound (Finset.univ:Finset α) u
    have hd':(2:ℤ)^(∑ m,u m)≤2^d:=pow_le_pow_right₀ (by norm_num) hu
    unfold familyPhi
    rw [Phi_eq_one_of_correct_leaf hi hT]
    omega
  | node x y t₁ t₂ ih₁ ih₂ =>
    obtain ⟨f₀,hf₀⟩:=exists_linExt P
    have hh:=hd f₀ hf₀
    simp only [CTree.pathLen] at hh
    have hd1:1≤d:=by omega
    have hpow:(2:ℤ)^d=2^(d-1)+2^(d-1):=by rw [←two_mul,←pow_succ'];congr 1;omega
    have hpos:(0:ℤ)≤2^(d-1):=pow_nonneg (by norm_num) _
    by_cases hxy:P.lt x y
    · have := ih₁ P (correct_lt_of_lt hT hxy) (d-1) fun f hf=>by
        have hh:=hd f hf
        simp only [CTree.pathLen,CTree.eval,if_pos (hf.2 x y hxy)] at hh
        omega
      omega
    · by_cases hyx:P.le y x
      · have := ih₂ P (correct_ge_of_le hT hyx) (d-1) fun f hf=>by
          have hh:=hd f hf
          have hn:¬f x<f y:=by
            rcases hyx with rfl|hlt
            · exact lt_irrefl _
            · exact not_lt_of_ge (Nat.le_of_lt (hf.2 y x hlt))
          simp only [CTree.pathLen,CTree.eval,if_neg hn] at hh
          omega
        omega
      · have hne:x≠y:=fun h=>hyx (Or.inl h.symm)
        have hyx':¬P.lt y x:=fun h=>hyx (Or.inr h)
        have hxy':¬P.le x y:=not_le_of_incomp hne.symm hxy
        have e₁:=ih₁ (P.add x y) (correct_add_left hT hyx) (d-1) fun f hf=>by
          have hh:=hd f hf.of_add
          simp only [CTree.pathLen,CTree.eval,if_pos (hf.lt_of_add hyx)] at hh
          omega
        have e₂:=ih₂ (P.add y x) (correct_add_right hT hxy') (d-1) fun f hf=>by
          have hh:=hd f hf.of_add
          have hn:¬f x<f y:=not_lt_of_ge (Nat.le_of_lt (hf.lt_of_add hxy'))
          simp only [CTree.pathLen,CTree.eval,if_neg hn] at hh
          omega
        have hp:=familyPhi_local P hi hin x y w hne hxy hyx'
        omega

#print axioms familyPhi_le_two_pow_of_cost
end LB
