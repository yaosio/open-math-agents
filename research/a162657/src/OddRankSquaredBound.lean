import FinitePoweredBudget
namespace OddRankSquaredBound
open Finset FinitePoweredBudget
set_option maxHeartbeats 8000000

theorem rat_antitone {j k:ℕ} (h:j≤k):rat k≤rat j:=by
  unfold rat
  have hj:0<2*(j:ℚ)+1:=by positivity
  have hk:0<2*(k:ℚ)+1:=by positivity
  have hh:(j:ℚ)≤k:=by exact_mod_cast h
  apply (div_le_div_iff₀ hk hj).2
  nlinarith

/-- Odd limiting abundancy squared is bounded by twice the number of
distinct bases plus one, independent of their sizes. -/
theorem odd_rank (S:Finset ℕ):(∏ k∈S,rat k)≤2*(S.card:ℚ)+1:=by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert k S hlt ih =>
    have hk:k∉S:=fun h=>lt_irrefl _ (hlt k h)
    have hSub:S⊆range k:=fun j hj=>mem_range.mpr (hlt j hj)
    have hCard:S.card≤k:=by simpa using card_le_card hSub
    have hRat:=rat_antitone hCard
    have hP:0≤∏ j∈S,rat j:=prod_nonneg fun j _=>le_trans zero_le_one (rat_one j)
    rw [prod_insert hk,card_insert_of_notMem hk,Nat.cast_succ]
    calc
      _≤rat S.card*(2*(S.card:ℚ)+1):=mul_le_mul hRat ih hP (le_trans zero_le_one (rat_one _))
      _=_:=by unfold rat;field_simp;ring

theorem product_card_square (S:Finset ℕ) (w:ℕ→ℚ)
    (hW:∀k∈S,0≤w k∧w k≤(2*(k:ℚ)+3)/(2*(k:ℚ)+2)):
    (∏ k∈S,w k)^2≤2*(S.card:ℚ)+1:=by
  rw [←prod_pow]
  exact (prod_le_prod (fun k _=>sq_nonneg _) (fun k hk=>(pow_le_pow_left₀ (hW k hk).1 (hW k hk).2 2).trans (ratio_bound k))).trans (odd_rank S)

#print axioms product_card_square
end OddRankSquaredBound
