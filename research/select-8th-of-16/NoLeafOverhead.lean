import PlaneChronology
namespace SelectionProjection.Certificate.WideGeneral

/-- At positive budget, refuting even one first comparison also rules
out every possible leaf: if a leaf worked, compare any two keys and
then return that very same leaf in both branches. Therefore grouped
nodes need no separately checked topological leaf witness. -/
theorem noLeaf_of_forbidden_cmp {n k b:ℕ} {P:Matrix n}
    {i j:Fin n} (hb:0<b)
    (hf:∀ a t:Tree n,¬selectsWithin (.cmp i j a t) (rel P) k b):
    ∀ e:Fin n,¬selectsWithin (.leaf e) (rel P) k b := by
  intro e he
  apply hf (.leaf e) (.leaf e)
  intro v hv hp
  have hs:=(he v hv hp).1
  by_cases hc:v i<v j
  · simp only [Tree.run,Tree.trace,hc,if_true,List.length_cons,List.length_nil]
    exact ⟨hs,by omega⟩
  · simp only [Tree.run,Tree.trace,hc,if_false,List.length_cons,List.length_nil]
    exact ⟨hs,by omega⟩

theorem hard_of_covered_comparisons {n k b:ℕ} {P:Matrix n}
    (hb:0<b)
    (hOne:∃ i j:Fin n,∀ a t:Tree n,¬selectsWithin (.cmp i j a t) (rel P) k b)
    (hAll:∀ i j:Fin n,i≠j→¬rel P i j→¬rel P j i→
      ∀ a t:Tree n,¬selectsWithin (.cmp i j a t) (rel P) k b):
    Hard P k b := by
  obtain ⟨i,j,hf⟩:=hOne
  have hE:b-1+1=b:=by omega
  unfold Hard
  rw [←hE]
  exact noSelection_of_forbidden_first (rel P) k (b-1)
    (by rw [hE]; exact noLeaf_of_forbidden_cmp hb hf)
    (by rw [hE]; exact hAll)

#print axioms hard_of_covered_comparisons
end SelectionProjection.Certificate.WideGeneral
