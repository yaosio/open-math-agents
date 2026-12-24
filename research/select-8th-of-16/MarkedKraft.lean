import LB.Key
import LB.Local
import LB.Tree
namespace LB
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Conditional KEY: a certificate with marked key in its below-set
must pay the extra unit of budget. -/
theorem marked_KEY_le_of_cost (P : SPO α) (i : ℕ) (m : α) (T : CTree α)
    (hT : Correct P i T) (d : ℕ)
    (hd : ∀ f, IsLinExt P f → T.pathLen f + (if f m < f (T.eval f) then 1 else 0) ≤ d) :
    (C P i).sup (fun s => aOf P (insert s.2 s.1) + bOf P s.1 + (if m∈s.1 then 1 else 0)) ≤ d := by
  classical
  refine Finset.sup_le fun s hs => ?_
  obtain ⟨-,f,hf,h1,h2⟩ := mem_C_def.1 hs
  have hRank := below_eq_of_realize h1 h2
  have hCard := (mem_Down.1 (mem_C.1 hs).1).2
  have he : T.eval f = s.2 := eq_of_card_below_eq hf.1 (by rw [hT f hf,hRank,hCard])
  have hh := key_le_pathLen hT (L := s.1) (e := s.2) hs hf h1 h2
  have hb := hd f hf
  rw [he] at hb
  have hiff : f m < f s.2 ↔ m∈s.1 := by
    rw [←hRank]; simp
  simp only [hiff] at hb
  omega

noncomputable def markedFG (P : SPO α) (i : ℕ) (m : α) : ℕ :=
  ∑ L ∈ Down P (i-1), if m∈L then psiL P L else 0

theorem markedFG_le_FG (P : SPO α) (i : ℕ) (m : α) : markedFG P i m ≤ FG P i := by
  rw [FG_eq_sum_psiL]
  unfold markedFG
  refine Finset.sum_le_sum fun L _ => ?_
  split <;> omega

lemma markedFG_add_eq (P : SPO α) (x y m : α) (i : ℕ) :
    markedFG (P.add x y) i m =
      ∑ L ∈ Down P (i-1), if m∈L then psiL (P.add x y) L else 0 := by
  classical
  unfold markedFG
  rw [Down_add,Finset.sum_filter]
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases hL : IsDownSet (P.add x y) L
  · simp [hL]
  · simp [hL,psiL_of_not_isDownSet hL]

theorem markedFG_subadd (P : SPO α) (i : ℕ) (x y m : α)
    (hne : x≠y) (hxy : ¬P.lt x y) (hyx : ¬P.lt y x) :
    markedFG P i m ≤ markedFG (P.add x y) i m + markedFG (P.add y x) i m := by
  classical
  rw [markedFG_add_eq,markedFG_add_eq,←Finset.sum_add_distrib]
  unfold markedFG
  refine Finset.sum_le_sum fun L hL => ?_
  by_cases hm : m∈L
  · simp only [hm,if_true]
    have hLP := (mem_Down.1 hL).1
    obtain ⟨w1,w2,w3,w4⟩ := world_L hne hxy hyx hLP
    have e0 := psiL_of_isDownSet hLP
    by_cases hx : x∈L <;> by_cases hy : y∈L
    · obtain ⟨e1,e2⟩ := w1 hx hy
      omega
    · obtain ⟨e1,e2⟩ := w2 hx hy
      omega
    · obtain ⟨e1,e2⟩ := w3 hx hy
      omega
    · have := w4 hx hy
      omega
  · simp [hm]

/-- A weighted Kraft potential: ordinary Phi* plus the FG lower bound
on leaves whose answer is above m. It is valid for arbitrary finite posets
and does not require the input tree to have bounded syntactic depth. -/
theorem markedPhi_le_two_pow_of_cost (P : SPO α) {i : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ Fintype.card α) (m : α)
    (T : CTree α) (hT : Correct P i T) (d : ℕ)
    (hd : ∀ f, IsLinExt P f → T.pathLen f + (if f m < f (T.eval f) then 1 else 0) ≤ d) :
    Phi P i + (markedFG P i m : ℤ) ≤ 2^d := by
  classical
  induction T generalizing P d with
  | leaf e =>
    have hphi := Phi_eq_one_of_correct_leaf hi hT
    have hfg := (counts_of_solved hi (solved_of_correct_leaf hT)).1
    have hm := markedFG_le_FG P i m
    rw [hfg] at hm
    by_cases hd0:d=0
    · have hzero : markedFG P i m = 0 := by
        unfold markedFG
        apply Finset.sum_eq_zero
        intro L hL
        by_cases hmem : m∈L
        · exfalso
          have hLc : L.card < Fintype.card α := by rw [(mem_Down.1 hL).2]; omega
          obtain ⟨a,ha⟩ := Finset.card_pos.mp (card_minimals_pos P (compl_nonempty_of_card_lt hLc))
          have hC : (L,a)∈C P i := mem_C.2 ⟨hL,ha⟩
          obtain ⟨_,f,hf,h1,h2⟩ := mem_C_def.1 hC
          have he : e=a := eq_of_card_below_eq hf.1 (by
            have h := hT f hf
            change (univ.filter fun u => f u < f e).card = i-1 at h
            rw [h,below_eq_of_realize h1 h2,(mem_Down.1 hL).2])
          have hb := hd f hf
          simp [CTree.pathLen,CTree.eval,he,h1 m hmem,hd0] at hb
        · simp [hmem]
      simp [hphi,hzero,hd0]
    · have hpow : (2:ℤ) ≤ 2^d := by
        have h1 : (2:ℤ)^1 ≤ 2^d := pow_le_pow_right₀ (by norm_num) (by omega)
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
        have hFG := markedFG_subadd P i x y m hne hxy hyx'
        omega

#print axioms marked_KEY_le_of_cost
#print axioms markedPhi_le_two_pow_of_cost
#print axioms markedFG_subadd
end LB
