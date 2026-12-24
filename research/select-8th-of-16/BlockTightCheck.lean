import BlockProjectionValid
import TightCheck
namespace SelectionProjection.Certificate
open Finset
/-- A tight cut excluding a retained first query needs only the hard
outcome of that projected query, not a separate proof of the entire
projected state. This removes a redundant dependency from certificates. -/
theorem blockRetainedCheck_sound {n m : ℕ} {P : Matrix n}
    {C : CutData n m} {k b c : ℕ} {i j : Fin n} {i' j' : Fin m}
    (h : BlockProjectionValid P C k b c)
    (hi : C.keep i = some i') (hj : C.keep j = some j')
    (hc : Hard (addEdge (C.induced P) i' j') (k-(maskSet n C.d).card) (b-c-1) ∨
          Hard (addEdge (C.induced P) j' i') (k-(maskSet n C.d).card) (b-c-1)) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel P) k b := by
  obtain ⟨hV,hz,hzP,hD,hU,hk,hkm,hcxy,hcb⟩ := h
  let K := C.toCut hV
  let z : Fin n → ℕ := fun i => (C.z i).val
  have hzi : Function.Injective z := fun a b h => hz (Fin.ext h)
  have hzp : ∀ i j, rel P i j → (i∈K.D∧j∈K.D)∨(i∈K.U∧j∈K.U) → z i < z j := hzP
  have hX : C.X P ⊆ K.D := Finset.filter_subset _ _
  have hY : C.Y P ⊆ K.U := Finset.filter_subset _ _
  have hXL : ∀ x ∈ C.X P, ∀ y, rel P x y → y ∈ K.U :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hYU : ∀ x ∈ C.Y P, ∀ y, rel P y x → y ∈ K.D :=
    fun x hx => (Finset.mem_filter.mp hx).2
  let f : Fin m := ⟨0, by omega⟩
  intro a t ht
  have hh := K.retained_first_children_blocks (rel P) (rel (C.induced P)) a t i j z hzi hzp
    hD hU (fun _ _ hp => hp) k b hk hkm (C.X P) (C.Y P) hX hY hXL hYU i' j' hi hj f ht
  have hbudget : b-((C.X P).card+(C.Y P).card)-1 ≤ b-c-1 := by omega
  rcases hc with hc|hc
  · refine hc ⟨a.project K.keep f (K.fixed z),?_⟩
    intro v hv hp
    obtain ⟨hr,hcost⟩ := hh.1 v hv (fun x y hxy => hp x y (branch_le_addEdge _ _ _ _ _ hxy))
    exact ⟨hr,hcost.trans hbudget⟩
  · refine hc ⟨t.project K.keep f (K.fixed z),?_⟩
    intro v hv hp
    obtain ⟨hr,hcost⟩ := hh.2 v hv (fun x y hxy => hp x y (branch_le_addEdge _ _ _ _ _ hxy))
    exact ⟨hr,hcost.trans hbudget⟩

/-- If the first comparison is deleted by the projection and cannot pay any
required charge, it costs an additional step. -/
theorem blockExtraCheck_sound {n m : ℕ} {P : Matrix n}
    {C : CutData n m} {k b c : ℕ} {i j : Fin n}
    (h : BlockProjectionValid P C k b c) (hne : i ≠ j)
    (hDel : C.keep i = none ∨ C.keep j = none)
    (p : Fin n × Fin n)
    (hp : ∀ hV : C.valid,
      p = if (C.toCut hV).fixed (fun i => (C.z i).val) i j then (i,j) else (j,i))
    (hSkip : p.1 ∈ maskSet n C.d ∨ p.2 ∈ maskSet n C.u)
    (hNoX : ¬ (p.1 ∈ C.X P ∧ p.2 ∉ maskSet n C.u))
    (hNoY : ¬ (p.2 ∈ C.Y P ∧ p.1 ∉ maskSet n C.d))
    (hc : Hard (C.induced P) (k-(maskSet n C.d).card) (b-c-1)) :
    ∀ a t : Tree n, ¬ selectsWithin (.cmp i j a t) (rel P) k b := by
  obtain ⟨hV,hz,hzP,hD,hU,hk,hkm,hcxy,hcb⟩ := h
  let K := C.toCut hV
  let z : Fin n → ℕ := fun i => (C.z i).val
  have hzi : Function.Injective z := fun a b h => hz (Fin.ext h)
  have hzp : ∀ i j, rel P i j → (i∈K.D∧j∈K.D)∨(i∈K.U∧j∈K.U) → z i < z j := hzP
  have hX : C.X P ⊆ K.D := Finset.filter_subset _ _
  have hY : C.Y P ⊆ K.U := Finset.filter_subset _ _
  have hXL : ∀ x ∈ C.X P, ∀ y, rel P x y → y ∈ K.U :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hYU : ∀ x ∈ C.Y P, ∀ y, rel P y x → y ∈ K.D :=
    fun x hx => (Finset.mem_filter.mp hx).2
  let f : Fin m := ⟨0, by omega⟩
  intro a t ht
  have hh := K.fixed_extra_first_blocks (rel P) (rel (C.induced P)) a t i j hne z hzi hzp
    hD hU (fun _ _ hp => hp) k b hk hkm (C.X P) (C.Y P) hX hY hXL hYU hDel
    p (hp hV) hSkip hNoX hNoY f ht
  have hbudget : b-((C.X P).card+(C.Y P).card+1) ≤ b-c-1 := by omega
  refine hc ⟨(.cmp i j a t : Tree n).project K.keep f (K.fixed z),?_⟩
  intro v hv hp
  obtain ⟨hr,hcost⟩ := hh v hv hp
  exact ⟨hr,hcost.trans hbudget⟩

#print axioms blockRetainedCheck_sound
#print axioms blockExtraCheck_sound
end SelectionProjection.Certificate
