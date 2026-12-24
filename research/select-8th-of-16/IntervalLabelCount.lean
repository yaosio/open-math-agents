import IntervalWordsCount
namespace LB
open Finset
variable {α:Type*} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 200000000
set_option linter.unusedSectionVars false

theorem bool_counts_length (w:List Bool):
    w.count true+w.count false=w.length := by
  induction w with
  | nil=>rfl
  | cons b w ih=>cases b <;> simp [List.count_cons] <;> omega

noncomputable def intervalLowIndex (k:ℕ) (s:α→Fin 3):ℕ :=
  (k-1-(intervalSet s 0).card)/2

noncomputable def intervalHighIndex (k:ℕ) (s:α→Fin 3):ℕ :=
  (Fintype.card α-k-(intervalSet s 2).card)/2

def IntervalLabelOK (P:SPO α) (k:ℕ) (s:α→Fin 3):Prop :=
  IntervalBlocks P s ∧
  (intervalSet s 0).card+2*intervalLowIndex k s=k-1 ∧
  (intervalSet s 2).card+2*intervalHighIndex k s=Fintype.card α-k ∧
  (intervalSet s 1).card=2*(intervalLowIndex k s+intervalHighIndex k s)+1 ∧
  intervalLowIndex k s+intervalHighIndex k s≤Fintype.card α

theorem intervalValid_iff_labelWord {P:SPO α} {k:ℕ} {s:α→Fin 3} {w:List Bool}:
    IntervalValid P k (s,w) ↔
      IntervalLabelOK P k s ∧
      w∈exactIntervalWords (intervalLowIndex k s+intervalHighIndex k s) (intervalLowIndex k s) := by
  rw [mem_exactIntervalWords]
  have hc:=bool_counts_length w
  constructor
  · rintro ⟨hg,hL,hU,hM,hN⟩
    dsimp only [Prod.fst,Prod.snd] at hL hU hM hN
    have hi:w.count true=intervalLowIndex k s:=by unfold intervalLowIndex;omega
    have hj:w.count false=intervalHighIndex k s:=by unfold intervalHighIndex;omega
    refine ⟨⟨hg,?_,?_,?_,?_⟩,?_,hi⟩ <;> omega
  · rintro ⟨⟨hg,hL,hU,hM,hN⟩,hw,hi⟩
    have hj:w.count false=intervalHighIndex k s:=by omega
    exact ⟨hg,by dsimp; rw [hi];exact hL,by dsimp;rw [hj];exact hU,
      by dsimp;rw [hw];exact hM,by dsimp;rw [hw];exact hN⟩

noncomputable def intervalWeight (P:SPO α) (k:ℕ) (s:α→Fin 3):ℕ := by
  classical
  exact if IntervalLabelOK P k s then
    Nat.choose (intervalLowIndex k s+intervalHighIndex k s) (intervalLowIndex k s)
    else 0

theorem interval_token_fiber_card (P:SPO α) (k:ℕ) (s:α→Fin 3):
    ((intervalTokens P k).filter fun t=>t.1=s).card=intervalWeight P k s := by
  classical
  unfold intervalWeight
  by_cases h:IntervalLabelOK P k s
  · rw [if_pos h,←card_exactIntervalWords]
    apply Finset.card_nbij' Prod.snd (fun w=>(s,w))
    · intro t ht
      obtain ⟨ht,hs⟩:=Finset.mem_filter.mp ht
      rcases t with ⟨v,w⟩
      change v=s at hs
      subst v
      exact (intervalValid_iff_labelWord.mp (mem_intervalTokens.mp ht)).2
    · intro w hw
      exact Finset.mem_filter.mpr ⟨mem_intervalTokens.mpr
        (intervalValid_iff_labelWord.mpr ⟨h,hw⟩),rfl⟩
    · intro t ht
      obtain ⟨_,hs⟩:=Finset.mem_filter.mp ht
      exact Prod.ext hs.symm rfl
    · intro w hw
      rfl
  · rw [if_neg h,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht,hs⟩:=Finset.mem_filter.mp ht
    rcases t with ⟨v,w⟩
    change v=s at hs
    subst v
    exact h (intervalValid_iff_labelWord.mp (mem_intervalTokens.mp ht)).1

theorem intervalTokens_card_eq_sum (P:SPO α) (k:ℕ):
    (intervalTokens P k).card=∑ s:α→Fin 3,intervalWeight P k s := by
  classical
  have h:=Finset.sum_card_fiberwise_eq_card_filter (intervalTokens P k) (univ : Finset (α→Fin 3)) Prod.fst
  have h':(∑ s:α→Fin 3,((intervalTokens P k).filter fun t=>t.1=s).card)=(intervalTokens P k).card:=by
    simpa using h
  calc
    _ = ∑ s:α→Fin 3,((intervalTokens P k).filter fun t=>t.1=s).card := h'.symm
    _ = _ := Finset.sum_congr rfl fun s _=>interval_token_fiber_card P k s

#print axioms intervalTokens_card_eq_sum
end LB
