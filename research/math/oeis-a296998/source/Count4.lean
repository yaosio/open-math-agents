import DoubleLink
import Incidence
import SumArithmetic
open Finset GridTriples GridDoubles GridGeometry

namespace GridResult
noncomputable section
open scoped Classical

def All4 (m n : ℕ) : Finset (Finset (Grid m n)) := (univ : Finset (Grid m n)).powersetCard 4

def Doubles (m n : ℕ) : Finset (Finset (Grid m n)) :=
  (All4 m n).filter (fun Q => countBad Q = 2)

def ColDoubles (m n : ℕ) : Finset (Finset (Grid m n)) :=
  (RowDoubles n m).map ((swapGrid n m).finsetCongr.toEmbedding)

theorem mem_ColDoubles_iff {m n : ℕ} (Q : Finset (Grid m n)) :
    Q ∈ ColDoubles m n ↔ Q.card = 4 ∧ Vertical Q ∧ countBad Q = 2 := by
  let e := swapGrid n m
  simp only [ColDoubles,mem_map,Equiv.toEmbedding_apply,Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨S,hS,rfl⟩
    obtain ⟨hc,⟨y,hy⟩,hb⟩ := (rowDouble_correct S).mp hS
    refine ⟨by simp [hc],⟨y,?_⟩,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      exact hy q hq
    · rw [swap_count,hb]
  · rintro ⟨hc,⟨x,hx⟩,hb⟩
    let S := Q.map e.symm.toEmbedding
    have hswap : S.map e.toEmbedding = Q := by simp [S,map_map]
    refine ⟨S,?_,hswap⟩
    apply (rowDouble_correct S).mpr
    refine ⟨by simp [S,hc],⟨x,?_⟩,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      exact hx q hq
    · have he := swap_count S
      change countBad (S.map e.toEmbedding) = countBad S at he
      rw [hswap,hb] at he
      exact he.symm

theorem doubles_eq (m n : ℕ) : Doubles m n = RowDoubles m n ∪ ColDoubles m n := by
  ext Q
  simp only [Doubles, All4,mem_filter,mem_powersetCard,subset_univ,true_and,mem_union,
    rowDouble_correct,mem_ColDoubles_iff]
  constructor
  · rintro ⟨hc,hb⟩
    rcases countBad_gt_one_line Q hc (by omega) with hh|hv
    · exact Or.inl ⟨hc,hh,hb⟩
    · exact Or.inr ⟨hc,hv,hb⟩
  · rintro (⟨hc,_,hb⟩|⟨hc,_,hb⟩) <;> exact ⟨hc,hb⟩

theorem doubles_disjoint (m n : ℕ) : Disjoint (RowDoubles m n) (ColDoubles m n) := by
  apply disjoint_left.mpr
  intro Q hR hC
  obtain ⟨hc,hh,_⟩ := (rowDouble_correct Q).mp hR
  obtain ⟨_,hv,_⟩ := (mem_ColDoubles_iff Q).mp hC
  have h := mixed_small hh hv
  rw [inter_self,hc] at h
  omega

theorem card_doubles (m n : ℕ) : (Doubles m n).card =
    n*(T m 3+2*T m 4) + m*(T n 3+2*T n 4) := by
  rw [doubles_eq,card_union_of_disjoint (doubles_disjoint m n),card_RowDoubles]
  simp [ColDoubles,card_RowDoubles]

-- Exact original combinatorial definition, generalized to rectangles.
def good (m n : ℕ) (S : Finset (Grid m n)) : Prop :=
  S.card = 4 ∧ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ¬ badTriple m n p q r

def a (m n : ℕ) : ℕ := ((univ : Finset (Grid m n)).powerset.filter (good m n)).card

theorem good_iff {m n : ℕ} (Q : Finset (Grid m n)) :
    good m n Q ↔ Q.card = 4 ∧ countBad Q = 0 := by
  unfold good countBad
  rw [card_eq_zero]
  constructor
  · rintro ⟨hc,hgood⟩
    refine ⟨hc,?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro T hT
    obtain ⟨hB,hsub⟩ := mem_filter.mp hT
    obtain ⟨_,p,hp,q,hq,r,hr,hbad⟩ := mem_Bad_iff.mp hB
    exact hgood p (hsub hp) q (hsub hq) r (hsub hr) hbad
  · rintro ⟨hc,hB⟩
    refine ⟨hc,?_⟩
    intro p hp q hq r hr hbad
    have hpq : p ≠ q := hbad.elim And.left And.left
    have hpr : p ≠ r := hbad.elim (fun h => h.2.1) (fun h => h.2.1)
    have hqr : q ≠ r := hbad.elim (fun h => h.2.2.1) (fun h => h.2.2.1)
    let T : Finset (Grid m n) := {p,q,r}
    have ht : T.card = 3 := by simp [T,hpq,hpr,hqr,card_insert_of_notMem]
    have hm : T ∈ (Bad m n).filter (· ⊆ Q) := by
      apply mem_filter.mpr
      refine ⟨mem_Bad_iff.mpr ⟨ht,p,by simp [T],q,by simp [T],r,by simp [T],hbad⟩,?_⟩
      simp [T,insert_subset,hp,hq,hr]
    rw [hB] at hm
    exact notMem_empty T hm

theorem rectangle_count (m n : ℕ) :
    a m n + (n*T m 2 + m*T n 2)*(m*n-3) =
    (m*n).choose 4 + n*(T m 3+2*T m 4) + m*(T n 3+2*T n 4) := by
  have h := GridIncidence.count_good (Bad m n)
    (fun S hS => (mem_Bad_iff.mp hS).1)
    (fun Q hQ => countBad_cap Q (mem_powersetCard.mp hQ).2)
  have ha : a m n = (((univ : Finset (Grid m n)).powersetCard 4).filter
    (fun Q => ((Bad m n).filter (· ⊆ Q)).card = 0)).card := by
    unfold a
    congr 1
    ext Q
    simp only [mem_filter,mem_powerset,mem_powersetCard,subset_univ,true_and,good_iff,countBad]
  rw [← ha,card_bad,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  change a m n + (n*T m 2 + m*T n 2)*(m*n-3) = (m*n).choose 4 + (Doubles m n).card at h
  rw [card_doubles] at h
  omega

#print axioms rectangle_count

theorem square_scaled (n : ℕ) (hn : 1 ≤ n) : 24*(a n n : ℤ) = GridCount.scaled n := by
  by_cases hsmall : n = 1
  · subst n
    have h := rectangle_count 1 1
    norm_num [T] at h
    norm_num [h,GridCount.scaled,Nat.choose]
  · have hl : 2 ≤ n := by omega
    have hn3 : 3 ≤ n*n := by nlinarith
    have h := congrArg (fun x : ℕ => (x:ℤ)) (rectangle_count n n)
    push_cast [Nat.cast_sub hn3] at h
    have h2 := twice_T n 2
    have h3 := twice_T n 3
    have h4 := twice_T n 4
    have hc := cast_choose4 (n*n) hn3
    push_cast at hc
    rw [← GridCount.counted_scaled]
    unfold GridCount.countedScaled
    linear_combination 24*h + hc - 24*(n:ℤ)*((n:ℤ)^2-3)*h2 +
      24*(n:ℤ)*h3 + 48*(n:ℤ)*h4

#print axioms square_scaled

-- Exact signed recurrence, in forward-shift notation. This is the original
-- conjecture for n>21 with m=n-21; the Nat subtractions in upstream were wrong.
theorem correct_recurrence (m : ℕ) (hm : 1 ≤ m) :
    GridCount.recurrence (fun n => (a n n : ℤ)) m = 0 := by
  have hr := GridCount.scaled_recurrence m
  have e (k : ℕ) : GridCount.scaled (m+k) = 24*(a (m+k) (m+k):ℤ) :=
    (square_scaled _ (by omega)).symm
  have em := (square_scaled m hm).symm
  unfold GridCount.recurrence at *
  simp_rw [e,em] at hr
  dsimp
  linarith

#print axioms correct_recurrence
end
end GridResult
