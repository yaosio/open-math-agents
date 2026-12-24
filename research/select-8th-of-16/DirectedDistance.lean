import SimpleExtension
import LB.Tree
import Mathlib.Data.Finset.Max
namespace SelectionProjection
open Finset

noncomputable def missingRelations {n:ℕ} (P Q:Fin n→Fin n→Prop):
    Finset (Fin n×Fin n) := by
  classical exact univ.filter (fun e=>Q e.1 e.2∧¬P e.1 e.2)

@[simp] theorem mem_missingRelations {n:ℕ} (P Q:Fin n→Fin n→Prop) (e:Fin n×Fin n):
    e∈missingRelations P Q ↔ Q e.1 e.2∧¬P e.1 e.2 := by
  classical simp [missingRelations]

/-- The missing edges in a target transitive order can be forced
one at a time in decreasing span in a fixed linear extension. -/
theorem directed_subset_transfer {n:ℕ} (Q:LB.SPO (Fin n))
    (P:Fin n→Fin n→Prop) (hSub:∀i j,P i j→Q.lt i j):
    TransfersBudget P Q.lt (missingRelations P Q.lt).card := by
  classical
  obtain ⟨z,hz⟩:=LB.exists_linExt Q
  have aux : ∀ N (R:Fin n→Fin n→Prop), (∀i j,R i j→Q.lt i j) →
      (missingRelations R Q.lt).card=N → TransfersBudget R Q.lt N := by
    intro N
    induction N with
    | zero =>
      intro R hs hN
      have he:missingRelations R Q.lt=∅:=Finset.card_eq_zero.mp hN
      intro k d t ht
      refine ⟨t,?_⟩
      intro v hv hp
      have hQ:∀i j,Q.lt i j→v i<v j:=by
        intro i j hq
        apply hp
        by_contra hi
        have hm: (i,j)∈missingRelations R Q.lt:=(mem_missingRelations _ _ _).mpr ⟨hq,hi⟩
        rw [he] at hm
        exact Finset.notMem_empty _ hm
      simpa using ht v hv hQ
    | succ N ih =>
      intro R hs hN
      have hNon:(missingRelations R Q.lt).Nonempty:=Finset.card_pos.mp (by omega)
      obtain ⟨⟨x,y⟩,he,hmax⟩:=Finset.exists_max_image (missingRelations R Q.lt)
        (fun e=>z e.2-z e.1) hNon
      obtain ⟨hxy,hMissing⟩:=(mem_missingRelations _ _ _).mp he
      have hne:x≠y:=Q.ne_of_lt hxy
      have hPred:∀i,R i x→R i y:=by
        intro i hix
        by_contra hiy
        have hqix:=hs i x hix
        have hqiy:=Q.trans hqix hxy
        have hm:(i,y)∈missingRelations R Q.lt:=(mem_missingRelations _ _ _).mpr ⟨hqiy,hiy⟩
        have hle:=hmax (i,y) hm
        have h1:=hz.2 i x hqix
        have h2:=hz.2 x y hxy
        dsimp at hle
        omega
      have hSucc:∀j,R y j→R x j:=by
        intro j hyj
        by_contra hxj
        have hqyj:=hs y j hyj
        have hqxj:=Q.trans hxy hqyj
        have hm:(x,j)∈missingRelations R Q.lt:=(mem_missingRelations _ _ _).mpr ⟨hqxj,hxj⟩
        have hle:=hmax (x,j) hm
        have h1:=hz.2 y j hqyj
        have h2:=hz.2 x y hxy
        dsimp at hle
        omega
      let S:=leftBranch R x y
      have hS:∀i j,S i j→Q.lt i j:=by
        intro i j hp
        rcases hp with hp|⟨rfl,rfl⟩
        · exact hs _ _ hp
        · exact hxy
      have hErase:missingRelations S Q.lt=(missingRelations R Q.lt).erase (x,y):=by
        ext e
        rcases e with ⟨u,v⟩
        simp only [mem_missingRelations,Finset.mem_erase,S,leftBranch,not_or]
        constructor
        · rintro ⟨hq,hr,hne⟩
          refine ⟨?_,hq,hr⟩
          intro h
          exact hne ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
        · rintro ⟨hne,hq,hr⟩
          exact ⟨hq,hr,fun h=>hne (Prod.ext h.1 h.2)⟩
      have hcard:(missingRelations S Q.lt).card=N:=by
        rw [hErase,Finset.card_erase_of_mem he,hN]
        omega
      have htrans:TransfersBudget R S 1:=(simpleForce R x y hne hPred hSucc).transferBudget
      exact htrans.comp (ih S hS hcard)
  exact aux _ P hSub rfl

/-- Directed distance inequality for selection, with no assumption
that the initial and target partial orders are nested. Discarding
initial knowledge outside Q cannot invalidate a solving algorithm. -/
theorem directed_distance {n:ℕ} (P:Fin n→Fin n→Prop) (Q:LB.SPO (Fin n)):
    TransfersBudget P Q.lt (missingRelations P Q.lt).card := by
  classical
  let A:Fin n→Fin n→Prop:=fun i j=>P i j∧Q.lt i j
  have hSub:∀i j,A i j→Q.lt i j:=fun _ _ h=>h.2
  have hm:missingRelations A Q.lt=missingRelations P Q.lt:=by
    ext e
    simp only [mem_missingRelations,A,not_and]
    tauto
  have h:=directed_subset_transfer Q A hSub
  rw [hm] at h
  intro k b t ht
  obtain ⟨u,hu⟩:=h k b t ht
  exact ⟨u,fun v hv hp=>hu v hv (fun i j hij=>hp i j hij.1)⟩

#print axioms directed_distance
end SelectionProjection
