import CycleCut
namespace Augment
open PathDouble CycleSplice CycleCut

def aug {A:Type} (P:System A) (a:A) : List (Option A) :=
  none::(P.row a).map some

theorem aug_nonempty {A:Type} (P:System A) (a:A) : aug P a≠[] := by simp [aug]

theorem aug_nodup {A:Type} (P:System A) (a:A) : (aug P a).Nodup := by
  rw [aug,List.nodup_cons]
  refine ⟨by simp [List.mem_map],?_⟩
  exact List.Pairwise.map some (fun a b h e=>h (Option.some.inj e)) (P.nodup a)

theorem aug_full {A:Type} (P:System A) (a:A) (b:Option A) : b∈aug P a := by
  cases b with
  | none => simp [aug]
  | some b => simp [aug,P.full a b]

def edges {A:Type} (P:System A) (a:A) : List (Option A × Option A) :=
  closed (aug P a) (aug_nonempty P a)

theorem aug_edges {A:Type} (P:System A) (a:A) :
    edges P a = [(none,some a)] ++
      (chain (P.row a)).map (fun p=>(some p.1,some p.2)) ++
      [(some (P.finish a),none)] := by
  have hp : (P.row a).map some ≠ [] := by
    intro h
    have H := congrArg List.head? h
    rw [List.head?_map,P.start_eq] at H
    simp at H
  have he : aug P a = [none]++(P.row a).map some := rfl
  unfold edges
  change closed ([none]++(P.row a).map some) (by simp) = _
  rw [two_cycle_join [none] ((P.row a).map some) (by simp) hp]
  have H := List.head?_eq_some_head hp
  rw [List.head?_map,P.start_eq] at H
  have J := List.getLast?_eq_some_getLast hp
  rw [List.getLast?_map,P.finish_eq] at J
  rw [←Option.some.inj H,←Option.some.inj J,chain_map]
  rfl

theorem edge_none_some {A:Type} (P:System A) (a i:A) :
    (none,some a)∈edges P i ↔ a=i := by
  rw [aug_edges]
  simp [List.mem_map]

theorem edge_some_none {A:Type} (P:System A) (a i:A) :
    (some a,none)∈edges P i ↔ a=P.finish i := by
  rw [aug_edges]
  simp [List.mem_map]

theorem edge_some_some {A:Type} (P:System A) (a b i:A) :
    (some a,some b)∈edges P i ↔ (a,b)∈chain (P.row i) := by
  rw [aug_edges]
  simp [List.mem_map]

theorem edge_cover {A:Type} (P:System A) (a b:Option A) (h:a≠b) :
    Unique (fun i=>(a,b)∈edges P i) := by
  cases a with
  | none =>
    cases b with
    | none => exact False.elim (h rfl)
    | some b =>
      exact ⟨b,(edge_none_some P b b).2 rfl,fun i hi=>((edge_none_some P b i).1 hi).symm⟩
  | some a =>
    cases b with
    | none =>
      obtain ⟨i,hi⟩ := P.finish_bij.2 a
      refine ⟨i,(edge_some_none P a i).2 hi.symm,?_⟩
      intro j hj
      exact P.finish_bij.1 (((edge_some_none P a j).1 hj).symm.trans hi.symm)
    | some b =>
      obtain ⟨i,hi,hu⟩ := P.cover a b (fun h1=>h (congrArg some h1))
      exact ⟨i,(edge_some_some P a b i).2 hi,fun j hj=>hu j ((edge_some_some P a b j).1 hj)⟩

end Augment
#print axioms Augment.edge_cover
