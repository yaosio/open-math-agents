import AxisCount
import Doubles
open Finset GridTriples GridDoubles
namespace GridGeometry
noncomputable section
open scoped Classical

theorem rowSet_eq_map {m n : ℕ} (y : Fin n) (c : Fin 3) (t s : ℕ)
    (h : s+span c*t<m) (f : Fin 4 → Fin m) (hf : StrictMono f)
    (h0 : (f 0).val = s) (h1 : (f 1).val = s+off1 c*t)
    (h2 : (f 2).val = s+off2 c*t) (h3 : (f 3).val = s+span c*t) :
    GridDoubles.rowSet y c t s h = univ.map (rowEmbed f hf y) := by
  have eq0 : (⟨s, by omega⟩ : Fin m) = f 0 := Fin.ext h0.symm
  have eq1 : (⟨s+off1 c*t, by rw [← h1]; exact (f 1).isLt⟩ : Fin m) = f 1 := Fin.ext h1.symm
  have eq2 : (⟨s+off2 c*t, by rw [← h2]; exact (f 2).isLt⟩ : Fin m) = f 2 := Fin.ext h2.symm
  have eq3 : (⟨s+span c*t, h⟩ : Fin m) = f 3 := Fin.ext h3.symm
  unfold GridDoubles.rowSet
  rw [eq0,eq1,eq2,eq3]
  ext p
  simp only [mem_map,mem_univ,true_and,rowEmbed,Function.Embedding.coeFn_mk,mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem rowDouble_correct {m n : ℕ} (Q : Finset (Grid m n)) :
    Q ∈ RowDoubles m n ↔ Q.card = 4 ∧ Horizontal Q ∧ countBad Q = 2 := by
  constructor
  · rintro h
    obtain ⟨y,c,t,s,ht,hs,rfl⟩ := mem_RowDoubles_iff.mp h
    have ho1 : off1 c ≤ span c := by fin_cases c <;> decide
    have ho2 : off2 c ≤ span c := by fin_cases c <;> decide
    have hl1 := Nat.mul_le_mul_right t ho1
    have hl2 := Nat.mul_le_mul_right t ho2
    let f : Fin 4 → Fin m := fun i =>
      if i=0 then ⟨s,by omega⟩ else
      if i=1 then ⟨s+off1 c*t,by omega⟩ else
      if i=2 then ⟨s+off2 c*t,by omega⟩ else
        ⟨s+span c*t,hs⟩
    have h0 : (f 0).val = s := by simp [f]
    have h1 : (f 1).val = s+off1 c*t := by simp [f]
    have h2 : (f 2).val = s+off2 c*t := by simp [f]
    have h3 : (f 3).val = s+span c*t := by simp [f]
    have hf : StrictMono f := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i <;> change (f _).val < (f _).val <;>
        simp [h0,h1,h2,h3] <;> fin_cases c <;> simp [span,off1,off2] <;> omega
    rw [rowSet_eq_map y c t s hs f hf h0 h1 h2 h3]
    refine ⟨by simp,⟨y,?_⟩,?_⟩
    · intro p hp
      obtain ⟨i,_,rfl⟩ := mem_map.mp hp
      rfl
    · rw [row_count]
      apply (countIndex_two f hf).mpr
      use t,ht
      fin_cases c <;> simp [span,off1,off2,h0,h1,h2,h3]
  · rintro ⟨hc,⟨y,hy⟩,hb⟩
    obtain ⟨f,hf,hQ,hcnt⟩ := countBad_horizontal Q hc y hy
    have hi : countIndex f = 2 := hcnt.symm.trans hb
    obtain ⟨t,ht,h|h|h⟩ := (countIndex_two f hf).mp hi
    · apply mem_RowDoubles_iff.mpr
      refine ⟨y,0,t,(f 0).val,ht,by simp [span]; rw [← h.2.2]; exact (f 3).isLt,?_⟩
      rw [hQ]
      apply rowSet_eq_map y 0 t (f 0).val _ f hf rfl
      all_goals simp [span,off1,off2,h.1,h.2.1,h.2.2]
    · apply mem_RowDoubles_iff.mpr
      refine ⟨y,1,t,(f 0).val,ht,by simp [span]; rw [← h.2.2]; exact (f 3).isLt,?_⟩
      rw [hQ]
      apply rowSet_eq_map y 1 t (f 0).val _ f hf rfl
      all_goals simp [span,off1,off2,h.1,h.2.1,h.2.2]
    · apply mem_RowDoubles_iff.mpr
      refine ⟨y,2,t,(f 0).val,ht,by simp [span]; rw [← h.2.2]; exact (f 3).isLt,?_⟩
      rw [hQ]
      apply rowSet_eq_map y 2 t (f 0).val _ f hf rfl
      all_goals simp [span,off1,off2,h.1,h.2.1,h.2.2]

end
end GridGeometry
