import DescendingLogBudget
namespace AcyclicFrontier
open Finset
open scoped BigOperators
set_option maxHeartbeats 10000000

/-- Acyclic weighted ledger: outgoing mass may expand by a nonnegative
budget g per row, but each individual row is bounded by the total
external input plus the expansion paid before it. -/
theorem frontier_max (S:Finset ℕ) {p:ℕ} (hp:p∈S)
    (hmax:∀q∈S,q≤p)
    (b I g:ℕ→ℝ) (c:ℕ→ℕ→ℝ)
    (hg:∀q∈S,0≤g q)
    (hEq:∀q∈S,b q≤I q+∑r∈S,if r<q then c r q else 0)
    (hOut:∀q∈S,(∑r∈S,if q<r then c q r else 0)≤b q+g q):
    b p≤(∑q∈S,I q)+(∑q∈S,g q) := by
  classical
  let T:=S.erase p
  have hT:insert p T=S:=insert_erase hp
  have hpT:p∉T:=by simp [T]
  have hlt:∀q∈T,q<p:=by
    intro q hq
    have h1:=hmax q (mem_of_mem_erase hq)
    have hn:=ne_of_mem_erase hq
    omega
  have hEqT:∀q∈T,b q≤I q+∑r∈T,if r<q then c r q else 0:=by
    intro q hq
    have h:=hEq q (mem_of_mem_erase hq)
    rw [←hT,sum_insert hpT,if_neg (not_lt_of_ge (hlt q hq).le),zero_add] at h
    exact h
  have hOutT:∀q∈T,c q p+(∑r∈T,if q<r then c q r else 0)≤b q+g q:=by
    intro q hq
    have h:=hOut q (mem_of_mem_erase hq)
    rw [←hT,sum_insert hpT,if_pos (hlt q hq)] at h
    exact h
  have hEqSum:∑q∈T,b q≤(∑q∈T,I q)+∑q∈T,∑r∈T,if r<q then c r q else 0:=by
    rw [←sum_add_distrib]
    exact sum_le_sum hEqT
  have hOutSum:(∑q∈T,c q p)+(∑q∈T,∑r∈T,if q<r then c q r else 0)≤
      (∑q∈T,b q)+(∑q∈T,g q):=by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum hOutT
  have hi:(∑q∈T,∑r∈T,if q<r then c q r else 0)=(∑q∈T,∑r∈T,if r<q then c r q else 0):=by
    rw [sum_comm]
  rw [hi] at hOutSum
  have hflow:∑q∈T,c q p≤(∑q∈T,I q)+(∑q∈T,g q):=by linarith
  have hpEq:=hEq p hp
  rw [←hT,sum_insert hpT,if_neg (lt_irrefl p),zero_add] at hpEq
  have hsum:(∑q∈T,if q<p then c q p else 0)=∑q∈T,c q p:=by
    apply sum_congr rfl
    intro q hq
    rw [if_pos (hlt q hq)]
  rw [hsum] at hpEq
  rw [←hT,sum_insert hpT,sum_insert hpT]
  linarith [hg p hp]

theorem frontier_bound (S:Finset ℕ) (b I g:ℕ→ℝ) (c:ℕ→ℕ→ℝ)
    (hI:∀q∈S,0≤I q) (hg:∀q∈S,0≤g q) (hc:∀q∈S,∀r∈S,0≤c q r)
    (hEq:∀q∈S,b q≤I q+∑r∈S,if r<q then c r q else 0)
    (hOut:∀q∈S,(∑r∈S,if q<r then c q r else 0)≤b q+g q):
    ∀p∈S,b p≤(∑q∈S,I q)+(∑q∈S,g q) := by
  classical
  intro p hp
  let T:=S.filter (fun q=>q≤p)
  have hpT:p∈T:=mem_filter.mpr ⟨hp,le_rfl⟩
  have hTS:T⊆S:=filter_subset _ _
  have hmax:∀q∈T,q≤p:=fun q hq=>(mem_filter.mp hq).2
  have hEqT:∀q∈T,b q≤I q+∑r∈T,if r<q then c r q else 0:=by
    intro q hq
    have h:=hEq q (hTS hq)
    have hh:(∑r∈S,if r<q then c r q else 0)=∑r∈T,if r<q then c r q else 0:=by
      rw [←sum_filter,←sum_filter]
      congr 1
      ext r
      simp only [T,mem_filter]
      have hqle:=hmax q hq
      constructor
      · rintro ⟨hr,hlt⟩
        exact ⟨⟨hr,hlt.le.trans hqle⟩,hlt⟩
      · rintro ⟨⟨hr,_⟩,hlt⟩
        exact ⟨hr,hlt⟩
    rw [hh] at h
    exact h
  have hOutT:∀q∈T,(∑r∈T,if q<r then c q r else 0)≤b q+g q:=by
    intro q hq
    calc
      _ ≤ ∑r∈S,if q<r then c q r else 0:=sum_le_sum_of_subset_of_nonneg hTS (fun r hr _=>by split <;> simp [hc q (hTS hq) r hr])
      _ ≤ _ :=hOut q (hTS hq)
  have h:=frontier_max T hpT hmax b I g c (fun q hq=>hg q (hTS hq)) hEqT hOutT
  exact h.trans (add_le_add (sum_le_sum_of_subset_of_nonneg hTS (fun q hq _=>hI q hq))
    (sum_le_sum_of_subset_of_nonneg hTS (fun q hq _=>hg q hq)))

#print axioms frontier_max
#print axioms frontier_bound
end AcyclicFrontier
