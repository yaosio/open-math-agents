import MarkedDual
namespace LB
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def markedC (P : SPO α) (i : ℕ) (m : α) : Finset (Finset α × α) :=
  (C P i).filter fun s=>m∈s.1

noncomputable def markedPhi (P : SPO α) (i : ℕ) (m : α) : ℤ :=
  (markedFG P i m:ℤ)+(markedDualFG P i m:ℤ)-(markedC P i m).card

theorem markedFG_add_ge (P : SPO α) (i : ℕ) (x y m : α)
    (hne:x≠y) (hxy:¬P.lt x y) (hyx:¬P.lt y x) :
    markedFG P i m +
      ∑ L∈(Down P (i-1)).filter (fun L=>m∈L∧x∈L∧y∈L), 2^bOf P L ≤
      markedFG (P.add x y) i m+markedFG (P.add y x) i m := by
  classical
  rw [markedFG_add_eq,markedFG_add_eq,Finset.sum_filter,←Finset.sum_add_distrib]
  unfold markedFG
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun L hL => ?_
  by_cases hm:m∈L
  · simp only [hm,if_true,true_and]
    have hLP := (mem_Down.1 hL).1
    obtain ⟨w1,w2,w3,w4⟩ := world_L hne hxy hyx hLP
    have e0 := psiL_of_isDownSet hLP
    by_cases hx : x∈L <;> by_cases hy : y∈L
    · obtain ⟨e1,e2⟩ := w1 hx hy
      simp only [hx,hy,and_self,if_true];omega
    · obtain ⟨e1,e2⟩ := w2 hx hy
      simp only [hx,hy,and_false,if_false];omega
    · obtain ⟨e1,e2⟩ := w3 hx hy
      simp only [hx,hy,false_and,if_false];omega
    · have := w4 hx hy
      simp only [hx,hy,false_and,if_false];omega
  · simp [hm]

/-- Count the marked-low compatible solutions whose initial sets obey
an arbitrary condition. Each eligible initial set contributes precisely
the number of its maximal candidates other than m. -/
theorem card_markedC_filter_A (P : SPO α) {i : ℕ} (hi : 1≤i) (m : α)
    (p : Finset α→Prop) [DecidablePred p] :
    ((markedC P i m).filter fun s=>p (insert s.2 s.1)).card =
      ∑ A∈(Down P i).filter p, if m∈A then markedCandidates P A m else 0 := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun s=>insert s.2 s.1) (t := (Down P i).filter p)]
  · refine Finset.sum_congr rfl fun A hA=>?_
    have hAp:=Finset.mem_filter.mp hA
    by_cases hm:m∈A
    · rw [if_pos hm]
      unfold markedCandidates
      refine Finset.card_nbij' Prod.snd (fun e=>(A.erase e,e)) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_coe,Finset.mem_filter,markedC] at hs
        obtain ⟨⟨⟨hsC,hsm⟩,-⟩,rfl⟩:=hs
        have he := (mem_C_iff_A hi).1 hsC
        exact Finset.mem_erase.mpr ⟨fun hh=>he.1 (hh ▸ hsm),he.2.2⟩
      · intro e he
        simp only [Finset.mem_coe] at he
        obtain ⟨hem,hex⟩:=Finset.mem_erase.mp he
        have heA:e∈A:=maximals_subset P A hex
        have hins:insert e (A.erase e)=A:=Finset.insert_erase heA
        simp only [Finset.mem_coe,Finset.mem_filter,markedC]
        refine ⟨⟨⟨mem_C_iff_A hi |>.2 ⟨Finset.notMem_erase e A,?_,?_⟩,Finset.mem_erase.mpr ⟨Ne.symm hem,hm⟩⟩,?_⟩,hins⟩
        · simpa only [hins] using hAp.1
        · simpa only [hins] using hex
        · simpa only [hins] using hAp.2
      · intro s hs
        simp only [Finset.mem_coe,Finset.mem_filter,markedC] at hs
        obtain ⟨⟨⟨hsC,_⟩,_⟩,rfl⟩:=hs
        have he:s.2∉s.1:=((mem_C_iff_A hi).1 hsC).1
        simp only [Finset.erase_insert he]
      · intro e _;rfl
    · rw [if_neg hm,Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      simp only [Finset.mem_filter,markedC] at hs
      exact hm (hs.2 ▸ Finset.mem_insert_of_mem hs.1.1.2)
  · intro s hs
    simp only [Finset.mem_coe,Finset.mem_filter,markedC] at hs ⊢
    exact ⟨((mem_C_iff_A hi).1 hs.1.1).2.1,hs.2⟩

theorem markedC_duplicate (P : SPO α) {i : ℕ} (hi:1≤i) (hin:i≤Fintype.card α)
    (x y m : α) (hne:x≠y) (hxy:¬P.lt x y) (hyx:¬P.lt y x) :
    (markedC (P.add x y) i m).card+(markedC (P.add y x) i m).card =
      (markedC P i m).card+
      ∑ L∈(Down P (i-1)).filter (fun L=>m∈L∧x∈L∧y∈L), (bOf P L+1)+
      ∑ A∈(Down P i).filter (fun A=>x∉A∧y∉A), (if m∈A then markedCandidates P A m else 0) := by
  classical
  have hu : markedC (P.add x y) i m ∪ markedC (P.add y x) i m=markedC P i m := by
    unfold markedC
    rw [←Finset.filter_union,C_union_eq hne]
  rw [←Finset.card_union_add_card_inter,hu]
  have hinter : markedC (P.add x y) i m ∩ markedC (P.add y x) i m =
      (C P i).filter (fun s=>m∈s.1∧x∈s.1∧y∈s.1) ∪
      (markedC P i m).filter (fun s=>x∉insert s.2 s.1∧y∉insert s.2 s.1) := by
    ext s
    simp only [markedC,Finset.mem_inter,Finset.mem_filter,Finset.mem_union]
    have hh:=mem_C_add_both (P:=P) (i:=i) hne hxy hyx (s:=s)
    tauto
  rw [hinter,Finset.card_union_of_disjoint]
  · rw [card_C_filter_L P i (fun L=>m∈L∧x∈L∧y∈L),
      card_markedC_filter_A P hi m (fun A=>x∉A∧y∉A),add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun L hL=>(bOf_add_one (Finset.mem_filter.1 hL).1 hi hin).symm
  · rw [Finset.disjoint_left]
    intro s hs hs'
    exact (Finset.mem_filter.mp hs').2.1 (Finset.mem_insert_of_mem (Finset.mem_filter.mp hs).2.2.1)

theorem markedPhi_local (P : SPO α) {i : ℕ} (hi:1≤i) (hin:i≤Fintype.card α)
    (x y m : α) (hne:x≠y) (hxy:¬P.lt x y) (hyx:¬P.lt y x) :
    markedPhi P i m ≤ markedPhi (P.add x y) i m+markedPhi (P.add y x) i m := by
  classical
  have hC:=markedC_duplicate P hi hin x y m hne hxy hyx
  have hF:=markedFG_add_ge P i x y m hne hxy hyx
  have hD:=markedDual_add_ge P i x y m hne hxy hyx
  have hL : ∑ L∈(Down P (i-1)).filter (fun L=>m∈L∧x∈L∧y∈L), (bOf P L+1) ≤
     ∑ L∈(Down P (i-1)).filter (fun L=>m∈L∧x∈L∧y∈L), 2^bOf P L :=
       Finset.sum_le_sum fun _ _=>succ_le_two_pow _
  have hA : ∑ A∈(Down P i).filter (fun A=>x∉A∧y∉A), (if m∈A then markedCandidates P A m else 0) ≤
       ∑ A∈(Down P i).filter (fun A=>x∉A∧y∉A), markedPsiA P A m := by
    refine Finset.sum_le_sum fun A hA=>?_
    have hAd: IsDownSet P A:=(mem_Down.mp (Finset.mem_filter.mp hA).1).1
    by_cases hm:m∈A
    · simpa [markedPsiA,hAd,hm] using positiveWeight_ge (markedCandidates P A m)
    · simp [markedPsiA,hm]
  unfold markedPhi
  omega

theorem markedDual_le_FGdual (P : SPO α) (i:ℕ) (m:α) :
    markedDualFG P i m ≤ FGdual P i := by
  classical
  unfold markedDualFG FGdual
  refine Finset.sum_le_sum fun A hA => ?_
  have hAd := (mem_Down.mp hA).1
  by_cases hm : m∈A
  · simp [markedPsiA,hAd,hm]
    by_cases hr : markedCandidates P A m=0
    · simp [positiveWeight,hr]
    · simp only [positiveWeight,hr,if_false]
      apply Nat.pow_le_pow_right (by norm_num)
      have hc : markedCandidates P A m ≤ (maximals P A).card := by
        unfold markedCandidates
        exact Finset.card_le_card (Finset.erase_subset _ _)
      unfold aOf
      omega
  · simp [markedPsiA,hm]

lemma markedFG_eq_zero_of_no_markedC (P : SPO α) {i:ℕ} (hi:1≤i) (hin:i≤Fintype.card α)
    (m:α) (h:markedC P i m=∅) : markedFG P i m=0 := by
  classical
  unfold markedFG
  refine Finset.sum_eq_zero fun L hL=>?_
  by_cases hm:m∈L
  · exfalso
    have hLc : L.card < Fintype.card α := by rw [(mem_Down.1 hL).2];omega
    obtain ⟨e,he⟩:=Finset.card_pos.mp (card_minimals_pos P (compl_nonempty_of_card_lt hLc))
    have hc:(L,e)∈C P i := mem_C.mpr ⟨hL,he⟩
    have he' : (L,e)∈markedC P i m := Finset.mem_filter.mpr ⟨hc,hm⟩
    simpa [h] using he'
  · simp [hm]

lemma markedDual_eq_zero_of_no_markedC (P:SPO α) {i:ℕ} (hi:1≤i) (m:α)
    (h:markedC P i m=∅) : markedDualFG P i m=0 := by
  classical
  unfold markedDualFG
  refine Finset.sum_eq_zero fun A hA=>?_
  by_cases hm:m∈A
  · have hAd := (mem_Down.mp hA).1
    by_cases hr:markedCandidates P A m=0
    · simp [markedPsiA,hAd,hm,positiveWeight,hr]
    · exfalso
      have hp:0<markedCandidates P A m := by omega
      obtain ⟨e,he⟩:=Finset.card_pos.mp hp
      obtain ⟨hem,hemx⟩:=Finset.mem_erase.mp he
      have heA:e∈A:=maximals_subset P A hemx
      have hins:insert e (A.erase e)=A:=Finset.insert_erase heA
      have hc:(A.erase e,e)∈C P i := (mem_C_iff_A hi).2 ⟨Finset.notMem_erase e A,
        by simpa only [hins] using hA,by simpa only [hins] using hemx⟩
      have he' : (A.erase e,e)∈markedC P i m := Finset.mem_filter.mpr ⟨hc,
        Finset.mem_erase.mpr ⟨Ne.symm hem,hm⟩⟩
      simpa [h] using he'
  · simp [markedPsiA,hm]

theorem markedPhi_eq_zero_of_no_markedC (P : SPO α) {i:ℕ} (hi:1≤i) (hin:i≤Fintype.card α)
    (m:α) (h:markedC P i m=∅) : markedPhi P i m=0 := by
  simp [markedPhi,markedFG_eq_zero_of_no_markedC P hi hin m h,
    markedDual_eq_zero_of_no_markedC P hi m h,h]

theorem markedPhi_le_one_of_leaf (P : SPO α) {i:ℕ} (hi:1≤i) (hin:i≤Fintype.card α)
    (m e:α) (h:Correct P i (.leaf e)) : markedPhi P i m≤1 := by
  classical
  by_cases hZ:markedC P i m=∅
  · rw [markedPhi_eq_zero_of_no_markedC P hi hin m hZ];norm_num
  · have hP:0<(markedC P i m).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hZ)
    obtain ⟨hF,hD,_⟩:=counts_of_solved hi (solved_of_correct_leaf h)
    have hf:=markedFG_le_FG P i m
    have hd:=markedDual_le_FGdual P i m
    rw [hF] at hf
    rw [hD] at hd
    unfold markedPhi
    omega

theorem no_markedC_of_leaf_zero (P : SPO α) {i:ℕ} (m e:α) (h:Correct P i (.leaf e))
    (hZ:∀ f, IsLinExt P f → ¬ f m < f e) : markedC P i m=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hc,hm⟩:=Finset.mem_filter.mp hs
  obtain ⟨hCard,f,hf,h1,h2⟩:=mem_C_def.mp hc
  have he:e=s.2 := eq_of_card_below_eq hf.1 (by
    have hr:=h f hf
    change (univ.filter fun u=>f u<f e).card=i-1 at hr
    rw [hr,below_eq_of_realize h1 h2,hCard])
  exact hZ f hf (by rw [he];exact h1 m hm)

/-- Weighted Fussenegger--Gabow potential for a marked lower-side key.
At the same overall integer budget d, leaves with m below the answer
have one fewer comparison. Both directed FG contributions are counted,
with the duplicated marked compatible pairs subtracted. -/
theorem fullMarkedPhi_le_two_pow_of_cost (P:SPO α) {i:ℕ}
    (hi:1≤i) (hin:i≤Fintype.card α) (m:α)
    (T:CTree α) (hT:Correct P i T) (d:ℕ)
    (hd:∀ f, IsLinExt P f → T.pathLen f+(if f m<f (T.eval f) then 1 else 0)≤d) :
    Phi P i+markedPhi P i m≤2^d := by
  classical
  induction T generalizing P d with
  | leaf e =>
    have hphi:=Phi_eq_one_of_correct_leaf hi hT
    have hm:=markedPhi_le_one_of_leaf P hi hin m e hT
    by_cases hd0:d=0
    · have hz : markedC P i m=∅ := no_markedC_of_leaf_zero P m e hT (by
        intro f hf hlt
        have hh:=hd f hf
        simp [CTree.pathLen,CTree.eval,hlt,hd0] at hh)
      simp [hphi,markedPhi_eq_zero_of_no_markedC P hi hin m hz,hd0]
    · have hpow:(2:ℤ)≤2^d := by
        have h1:(2:ℤ)^1≤2^d:=pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using h1
      omega
  | node x y t₁ t₂ ih₁ ih₂ =>
    obtain ⟨f₀,hf₀⟩ := exists_linExt P
    have hh := hd f₀ hf₀
    simp only [CTree.pathLen] at hh
    have hd1 : 1≤d := by omega
    have hpow : (2:ℤ)^d = 2^(d-1)+2^(d-1) := by
      rw [←two_mul,←pow_succ'];congr 1;omega
    have hpos : (0:ℤ)≤2^(d-1) := pow_nonneg (by norm_num) _
    by_cases hxy : P.lt x y
    · have := ih₁ P (correct_lt_of_lt hT hxy) (d-1) fun f hf => by
        have hh := hd f hf
        simp only [CTree.pathLen,CTree.eval,if_pos (hf.2 x y hxy)] at hh
        omega
      omega
    · by_cases hyx : P.le y x
      · have := ih₂ P (correct_ge_of_le hT hyx) (d-1) fun f hf => by
          have hh := hd f hf
          have hn : ¬ f x < f y := by
            rcases hyx with rfl | hlt
            · exact lt_irrefl _
            · exact not_lt_of_ge (Nat.le_of_lt (hf.2 y x hlt))
          simp only [CTree.pathLen,CTree.eval,if_neg hn] at hh
          omega
        omega
      · have hne : x≠y := fun h => hyx (Or.inl h.symm)
        have hyx' : ¬P.lt y x := fun h => hyx (Or.inr h)
        have hxy' : ¬P.le x y := not_le_of_incomp hne.symm hxy
        have e₁ := ih₁ (P.add x y) (correct_add_left hT hyx) (d-1) fun f hf => by
          have hh := hd f hf.of_add
          simp only [CTree.pathLen,CTree.eval,if_pos (hf.lt_of_add hyx)] at hh
          omega
        have e₂ := ih₂ (P.add y x) (correct_add_right hT hxy') (d-1) fun f hf => by
          have hh := hd f hf.of_add
          have hn : ¬ f x < f y := not_lt_of_ge (Nat.le_of_lt (hf.lt_of_add hxy'))
          simp only [CTree.pathLen,CTree.eval,if_neg hn] at hh
          omega
        have hPhi := local_ineq hi hin hne hxy hyx'
        have hFG := markedPhi_local P hi hin x y m hne hxy hyx'
        omega


#print axioms markedPhi_local
#print axioms fullMarkedPhi_le_two_pow_of_cost
end LB
