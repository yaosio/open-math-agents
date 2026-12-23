import DensityOneLedger
namespace DescendingMass
open Finset
open scoped BigOperators
set_option maxHeartbeats 9000000

/-- A finite directed acyclic ledger cannot amplify mass exponentially:
each unit enters once, can travel at most |S| times, and cannot be
duplicated between outgoing edges. -/
theorem weighted_conservation (S:Finset ℕ) (b I:ℕ→ℝ) (c:ℕ→ℕ→ℝ)
    (_hI:∀p∈S,0≤I p) (hC:∀q∈S,∀p∈S,0≤c q p)
    (hEq:∀p∈S,b p=I p+∑q∈S,if p<q then c q p else 0)
    (hOut:∀q∈S,(∑p∈S,if p<q then c q p else 0)≤b q):
    (∑p∈S,b p)≤∑p∈S,((S.filter (fun r=>r≤p)).card:ℝ)*I p := by
  classical
  let w:=fun p:ℕ=>((S.filter (fun r=>r≤p)).card:ℝ)
  have hw0:∀p∈S,1≤w p:=by
    intro p hp
    have hh:0<(S.filter (fun r=>r≤p)).card:=card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,le_rfl⟩⟩
    have hh1:1≤(S.filter (fun r=>r≤p)).card:=by omega
    unfold w
    exact_mod_cast hh1
  have hwlt:∀p∈S,∀q∈S,p<q→w p≤w q-1:=by
    intro p hp q hq hpq
    have hn:q∉S.filter (fun r=>r≤p):=fun h=>not_le_of_gt hpq (mem_filter.mp h).2
    have hsub:insert q (S.filter (fun r=>r≤p))⊆S.filter (fun r=>r≤q):=by
      intro r hr
      rcases mem_insert.mp hr with rfl|hr
      · exact mem_filter.mpr ⟨hq,le_rfl⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hr).1,((mem_filter.mp hr).2).trans hpq.le⟩
    have hh:=card_le_card hsub
    rw [card_insert_of_notMem hn] at hh
    have hh':w p+1≤w q:=by unfold w;exact_mod_cast hh
    linarith
  have hweighted:(∑p∈S,w p*b p)=(∑p∈S,w p*I p)+
      ∑q∈S,∑p∈S,if p<q then w p*c q p else 0:=by
    calc
      _ = ∑p∈S,w p*(I p+∑q∈S,if p<q then c q p else 0):=by
        apply sum_congr rfl;intro p hp;rw [hEq p hp]
      _ = (∑p∈S,w p*I p)+∑p∈S,∑q∈S,if p<q then w p*c q p else 0:=by
        simp only [mul_add,sum_add_distrib,mul_sum]
        congr 1
        apply sum_congr rfl
        intro p hp
        apply sum_congr rfl
        intro q hq
        split <;> simp
      _ = _ := by rw [sum_comm (s:=S) (t:=S)]
  have hle:(∑q∈S,∑p∈S,if p<q then w p*c q p else 0)≤
      ∑q∈S,(w q-1)*b q:=by
    apply sum_le_sum
    intro q hq
    have hwq:0≤w q-1:=by linarith [hw0 q hq]
    calc
      _ ≤ ∑p∈S,(w q-1)*(if p<q then c q p else 0):=by
        apply sum_le_sum
        intro p hp
        by_cases h:p<q
        · simp [h];exact mul_le_mul_of_nonneg_right (hwlt p hp q hq h) (hC q hq p hp)
        · simp [h]
      _ = (w q-1)*(∑p∈S,if p<q then c q p else 0):=by rw [mul_sum]
      _ ≤ _ :=mul_le_mul_of_nonneg_left (hOut q hq) hwq
  have hid:(∑q∈S,(w q-1)*b q)=(∑q∈S,w q*b q)-(∑q∈S,b q):=by
    simp only [sub_mul,one_mul,sum_sub_distrib]
  rw [hid] at hle
  have hmass:(∑p∈S,b p)≤∑p∈S,w p*I p:=by linarith
  exact hmass

theorem conservation (S:Finset ℕ) (b I:ℕ→ℝ) (c:ℕ→ℕ→ℝ)
    (hI:∀p∈S,0≤I p) (hC:∀q∈S,∀p∈S,0≤c q p)
    (hEq:∀p∈S,b p=I p+∑q∈S,if p<q then c q p else 0)
    (hOut:∀q∈S,(∑p∈S,if p<q then c q p else 0)≤b q):
    (∑p∈S,b p)≤(S.card:ℝ)*(∑p∈S,I p) := by
  calc
    _ ≤ ∑p∈S,((S.filter (fun r=>r≤p)).card:ℝ)*I p :=
      weighted_conservation S b I c hI hC hEq hOut
    _ ≤ ∑p∈S,(S.card:ℝ)*I p:=by
      apply sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_right _ (hI p hp)
      exact_mod_cast card_le_card (filter_subset (fun r=>r≤p) S)
    _ = _ :=by rw [mul_sum]

#print axioms weighted_conservation
#print axioms conservation
end DescendingMass
