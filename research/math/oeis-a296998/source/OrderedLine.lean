import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

open Finset
namespace GridGeometry

/-- Four collinear grid points have an increasing-coordinate enumeration. -/
theorem horizontal_order {m n : ℕ} (Q : Finset (Fin m × Fin n))
    (hQ : Q.card = 4) (y : Fin n) (hy : ∀ p ∈ Q, p.2 = y) :
    ∃ f : Fin 4 → Fin m, StrictMono f ∧
      Q = (univ : Finset (Fin 4)).image (fun i => (f i, y)) := by
  classical
  let S := Q.image Prod.fst
  have hS : S.card = 4 := by
    rw [← hQ]
    apply card_image_iff.mpr
    intro a ha b hb h
    exact Prod.ext h ((hy a ha).trans (hy b hb).symm)
  let g := S.orderIsoOfFin hS
  let f : Fin 4 → Fin m := fun i => (g i).val
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    exact g.strictMono hij
  · ext p
    constructor
    · intro hp
      have hmem : p.1 ∈ S := mem_image.mpr ⟨p,hp,rfl⟩
      apply mem_image.mpr
      refine ⟨g.symm ⟨p.1,hmem⟩, mem_univ _, ?_⟩
      apply Prod.ext
      · change (g (g.symm ⟨p.1,hmem⟩)).val = p.1
        rw [g.apply_symm_apply]
      · exact (hy p hp).symm
    · intro hp
      obtain ⟨i,_,he⟩ := mem_image.mp hp
      have hi : f i ∈ S := (g i).property
      obtain ⟨q,hq,heq⟩ := mem_image.mp hi
      have hqp : q = p := Prod.ext (heq.trans (congrArg Prod.fst he))
        ((hy q hq).trans (congrArg Prod.snd he))
      rwa [← hqp] 

end GridGeometry
