import GroupedFirstBlocks
namespace SelectionProjection
open Finset

/-- If a deleted key occurs in a query, the fixed orientation of that query
points out of the lower deleted block or into the upper deleted block. -/
theorem Cut.fixed_deleted_skip {n m:ℕ} (C:Cut n m) (z:Fin n→ℕ)
    (i j:Fin n) (hDel:C.keep i=none∨C.keep j=none) :
    let p:=if C.fixed z i j then (i,j) else (j,i)
    p.1∈C.D∨p.2∈C.U := by
  have hc:(i∈C.D∨i∈C.U)∨(j∈C.D∨j∈C.U) := by
    rcases hDel with h|h
    · exact Or.inl (C.none_in_blocks h)
    · exact Or.inr (C.none_in_blocks h)
  by_cases a:i∈C.D <;> by_cases b:i∈C.U <;> by_cases c:j∈C.D <;> by_cases d:j∈C.U <;>
    simp_all [Cut.fixed]
  all_goals split <;> simp_all

namespace Certificate
/-- With zero charged comparisons, any deleted first query is wasted;
there is no need to establish the two non-charging guards. -/
theorem grouped_extra_first_zero {n m:ℕ} {P : Matrix n} {C:CutData n m}
    {W:Matrix m} {k b:ℕ} {i j:Fin n}
    (hcut:BlockProjectionValid P C k b 0) (hne:i≠j)
    (hDel:C.keep i=none∨C.keep j=none)
    (he:∀ a d,rel (C.induced P) a d→ rel W a d)
    (hw:Hard W (k-(maskSet n C.d).card) (b-1)) :
    ∀ a t:Tree n,¬selectsWithin (.cmp i j a t) (rel P) k b := by
  obtain ⟨hV,hz,hzP,hD,hU,hk,hkm,_,_⟩:=hcut
  let K:=C.toCut hV
  let z:Fin n→ℕ:=fun i=>(C.z i).val
  have hzi:Function.Injective z:=fun a b h=>hz (Fin.ext h)
  have hzp:∀ i j,rel P i j→(i∈K.D∧j∈K.D)∨(i∈K.U∧j∈K.U)→z i<z j:=hzP
  let f:Fin m:=⟨0,by omega⟩
  let p:=if K.fixed z i j then (i,j) else (j,i)
  have hskip:p.1∈K.D∨p.2∈K.U:=K.fixed_deleted_skip z i j hDel
  intro a t ht
  have hh:=K.fixed_extra_first_blocks (rel P) (rel (C.induced P)) a t i j hne z hzi hzp
    hD hU (fun _ _ hp=>hp) k b hk hkm ∅ ∅ (by simp) (by simp)
    (by simp) (by simp) hDel p rfl hskip (by simp) (by simp) f ht
  refine hw ⟨(.cmp i j a t : Tree n).project K.keep f (K.fixed z),?_⟩
  intro v hv hp
  have h:=hh v hv (fun x y hxy=>hp x y (he x y hxy))
  simpa [K,CutData.toCut] using h

#print axioms grouped_extra_first_zero
end Certificate
end SelectionProjection
