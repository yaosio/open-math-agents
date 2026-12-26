import Augment
import IsoCore

namespace Reroot
open PathDouble CycleSplice CycleCut LatinProlong IsoCore

-- Relabel a directed Hamilton decomposition and move its chosen root to the front.
theorem split_mem {A:Type} (x:A) (l:List A) (h:x∈l) : ∃ p q,l=p++x::q := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨[],l,rfl⟩
    · obtain ⟨p,q,H⟩:=ih h
      exact ⟨y::p,q,by simp [H]⟩

theorem map_some_of_no_none {A:Type} (l:List (Option A)) (h:none∉l) :
    ∃ r:List A, l=r.map some := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    cases x with
    | none => simp at h
    | some x =>
      obtain ⟨r,H⟩:=ih (by simpa using h)
      exact ⟨x::r,by simp [H]⟩

structure Cycles (A I:Type) where
  row : I → List (Option A)
  nonempty : ∀ i,row i≠[]
  nodup : ∀ i,(row i).Nodup
  full : ∀ i a,a∈row i
  cover : ∀ a b,a≠b → Unique (fun i=>(a,b)∈closed (row i) (nonempty i))

def fromSystem {A:Type} (P:System A) : Cycles A A where
  row:=Augment.aug P
  nonempty:=Augment.aug_nonempty P
  nodup:=Augment.aug_nodup P
  full:=Augment.aug_full P
  cover:=Augment.edge_cover P

-- Cut only the seam immediately before the root; the closing arc is restored.
theorem rotate_closed {A:Type} (p q:List A) (hp:p≠[]) (hq:q≠[])
    (h:p++q≠[]) (h':q++p≠[]) (a b:A) :
    (a,b)∈closed (p++q) h ↔ (a,b)∈closed (q++p) h' := by
  rw [two_cycle_join p q hp hq h,two_cycle_join q p hq hp h']
  simp only [List.mem_append,List.mem_singleton]
  grind only

structure RootedRow {A:Type} (l:List (Option A)) (hl:l≠[]) where
  path : List A
  perm : (none::path.map some).Perm l
  edge : ∀ a b, (a,b)∈closed (none::path.map some) (by simp) ↔ (a,b)∈closed l hl

theorem closed_congr {A:Type} (l r:List A) (hl:l≠[]) (hr:r≠[]) (e:l=r) :
    closed l hl = closed r hr := by cases e; rfl

theorem root_row {A:Type} (l:List (Option A)) (hl:l≠[]) (nd:l.Nodup)
    (hr:none∈l) : Nonempty (RootedRow l hl) := by
  obtain ⟨p,q,H⟩:=split_mem none l hr
  have nd' : (none::(q++p)).Nodup := by
    have hp : (none::(q++p)).Perm l := by
      rw [H]
      change ((none::q)++p).Perm (p++none::q)
      exact List.perm_append_comm
    exact hp.nodup_iff.mpr nd
  obtain ⟨r,E⟩:=map_some_of_no_none (q++p) (List.nodup_cons.mp nd').1
  have R : none::r.map some = (none::q)++p := by rw [←E]; rfl
  refine ⟨⟨r,?_,?_⟩⟩
  · rw [R,H]
    exact List.perm_append_comm
  · intro a b
    rw [closed_congr _ _ _ (by cases p <;> simp) R, closed_congr _ _ _ (by cases p <;> simp) H]
    cases p with
    | nil => rw [closed_congr _ _ _ (by simp) (by simp : (none::q)++[] = none::q)]; rfl
    | cons x p =>
      have hh : (x::p)++none::q ≠ [] := by simp
      have hh' : (none::q)++x::p ≠ [] := by simp
      have F := rotate_closed (x::p) (none::q) (by simp) (by simp) hh hh' a b
      exact F.symm

noncomputable def rooted {A I:Type} (C:Cycles A I) (i:I) :
    RootedRow (C.row i) (C.nonempty i) :=
  Classical.choice (root_row _ _ (C.nodup i) (C.full i none))

noncomputable def path {A I:Type} (C:Cycles A I) (i:I) : List A := (rooted C i).path

theorem path_full {A I:Type} (C:Cycles A I) (i:I) (a:A) : a∈path C i := by
  have H := (rooted C i).perm.mem_iff.mpr (C.full i (some a))
  simpa [path] using H

theorem path_nodup {A I:Type} (C:Cycles A I) (i:I) : (path C i).Nodup := by
  have H := (rooted C i).perm.nodup_iff.mpr (C.nodup i)
  have H' := (List.nodup_cons.mp H).2
  exact List.Pairwise.of_map some (fun _ _ h e => h (congrArg some e)) H'

theorem path_ne {A I:Type} (C:Cycles A I) (a:A) (i:I) : path C i≠[] := by
  intro h
  have H:=path_full C i a
  simp [h] at H

noncomputable def start {A I:Type} (C:Cycles A I) (a:A) (i:I) : A :=
  (path C i).head (path_ne C a i)

noncomputable def finish {A I:Type} (C:Cycles A I) (a:A) (i:I) : A :=
  (path C i).getLast (path_ne C a i)

theorem edge_eq {A I:Type} (C:Cycles A I) (a:A) (i:I) :
    closed (none::(path C i).map some) (by simp) =
      [(none,some (start C a i))] ++
      (chain (path C i)).map (fun p=>(some p.1,some p.2)) ++
      [(some (finish C a i),none)] := by
  have hn : (path C i).map some ≠ [] := by simp [path_ne C a i]
  change closed ([none]++(path C i).map some) (by simp) = _
  rw [two_cycle_join [none] ((path C i).map some) (by simp) hn]
  have H := List.head?_eq_some_head hn
  rw [List.head?_map,List.head?_eq_some_head (path_ne C a i)] at H
  have J := List.getLast?_eq_some_getLast hn
  rw [List.getLast?_map,List.getLast?_eq_some_getLast (path_ne C a i)] at J
  rw [←Option.some.inj H,←Option.some.inj J,chain_map]
  rfl

theorem start_iff {A I:Type} (C:Cycles A I) (a b:A) (i:I) :
    (none,some b)∈closed (C.row i) (C.nonempty i) ↔ b=start C a i := by
  rw [←(rooted C i).edge,show (rooted C i).path=path C i from rfl,edge_eq C a i]
  simp [List.mem_map]

theorem finish_iff {A I:Type} (C:Cycles A I) (a b:A) (i:I) :
    (some b,none)∈closed (C.row i) (C.nonempty i) ↔ b=finish C a i := by
  rw [←(rooted C i).edge,show (rooted C i).path=path C i from rfl,edge_eq C a i]
  simp [List.mem_map]

theorem arc_iff {A I:Type} (C:Cycles A I) (a b c:A) (i:I) :
    (some b,some c)∈closed (C.row i) (C.nonempty i) ↔ (b,c)∈chain (path C i) := by
  rw [←(rooted C i).edge,show (rooted C i).path=path C i from rfl,edge_eq C a i]
  simp [List.mem_map]

theorem start_bij {A I:Type} (C:Cycles A I) (a:A) : Bij (start C a) := by
  refine ⟨?_,?_⟩
  · intro i j h
    obtain ⟨k,hk,hu⟩:=C.cover none (some (start C a j)) (by simp)
    exact (hu i ((start_iff C a _ i).2 h.symm)).trans
      (hu j ((start_iff C a _ j).2 rfl)).symm
  · intro b
    obtain ⟨i,hi,_⟩:=C.cover none (some b) (by simp)
    exact ⟨i,((start_iff C a b i).1 hi).symm⟩

theorem finish_bij {A I:Type} (C:Cycles A I) (a:A) : Bij (finish C a) := by
  refine ⟨?_,?_⟩
  · intro i j h
    obtain ⟨k,hk,hu⟩:=C.cover (some (finish C a j)) none (by simp)
    exact (hu i ((finish_iff C a _ i).2 h.symm)).trans
      (hu j ((finish_iff C a _ j).2 rfl)).symm
  · intro b
    obtain ⟨i,hi,_⟩:=C.cover (some b) none (by simp)
    exact ⟨i,((finish_iff C a b i).1 hi).symm⟩

noncomputable def normalize {A I:Type} (C:Cycles A I) (a:A) : System A := by
  let e:=ofBij (start C a) (start_bij C a)
  refine ⟨fun b=>path C (e.inv b), fun b=>finish C a (e.inv b),?_,?_,?_,?_,?_,?_⟩
  · intro b
    rw [List.head?_eq_some_head (path_ne C a (e.inv b))]
    exact congrArg some (e.right b)
  · intro b
    exact List.getLast?_eq_some_getLast _
  · intro b; exact path_nodup C _
  · intro b c; exact path_full C _ _
  · exact comp_bij e.inv (finish C a) (invBij e) (finish_bij C a)
  · intro b c h
    obtain ⟨i,hi,hu⟩:=C.cover (some b) (some c) (fun he=>h (Option.some.inj he))
    refine ⟨e.to i,?_,?_⟩
    · simp only [e.left]
      exact (arc_iff C a b c i).1 hi
    · intro j hj
      have H:=hu (e.inv j) ((arc_iff C a b c _).2 hj)
      rw [←e.right j,H]

theorem closed_map {A B:Type} (f:A→B) (l:List A) (h:l≠[]) (hm:l.map f≠[]) :
    closed (l.map f) hm = (closed l h).map (fun p=>(f p.1,f p.2)) := by
  unfold closed
  rw [chain_map,List.map_append]
  have H:=List.head?_eq_some_head hm
  rw [List.head?_map,List.head?_eq_some_head h] at H
  have J:=List.getLast?_eq_some_getLast hm
  rw [List.getLast?_map,List.getLast?_eq_some_getLast h] at J
  rw [←Option.some.inj H,←Option.some.inj J]
  rfl

def relabelCycles {A B I:Type} (C:Cycles A I) (e:Iso (Option A) (Option B)) :
    Cycles B I where
  row i := (C.row i).map e.to
  nonempty i := by simp [C.nonempty i]
  nodup i := List.Pairwise.map e.to (fun _ _ h q=>h ((toBij e).1 q)) (C.nodup i)
  full i b := List.mem_map.mpr ⟨e.inv b,C.full i _,e.right b⟩
  cover := by
    intro a b h
    have h' : e.inv a≠e.inv b := fun he=>h ((invBij e).1 he)
    have H (i:I) : (a,b)∈closed ((C.row i).map e.to) (by simp [C.nonempty i]) ↔
        (e.inv a,e.inv b)∈closed (C.row i) (C.nonempty i) := by
      rw [closed_map e.to _ (C.nonempty i)]
      constructor
      · intro h
        obtain ⟨⟨x,y⟩,hm,he⟩:=List.mem_map.mp h
        have hx : x=e.inv a := (toBij e).1 ((congrArg Prod.fst he).trans (e.right a).symm)
        have hy : y=e.inv b := (toBij e).1 ((congrArg Prod.snd he).trans (e.right b).symm)
        rwa [hx,hy] at hm
      · intro h
        exact List.mem_map.mpr ⟨(e.inv a,e.inv b),h,by simp [e.right]⟩
    obtain ⟨i,hi,hu⟩:=C.cover _ _ h'
    exact ⟨i,(H i).2 hi,fun j hj=>hu j ((H j).1 hj)⟩

noncomputable def swapRoot {A:Type} (a:A) : Iso (Option A) (Option A) := by
  classical
  let f : Option A→Option A := fun x=>if x=none then some a else if x=some a then none else x
  have H : ∀ x,f (f x)=x := by
    intro x
    by_cases h:x=none
    · subst x; simp [f]
    · by_cases h':x=some a
      · subst x; simp [f]
      · simp [f,h,h']
  exact ⟨f,f,H,H⟩

noncomputable def reroot {A:Type} (P:System A) (a:A) : System A :=
  normalize (relabelCycles (fromSystem P) (swapRoot a)) a

theorem normalize_endpoint {A I:Type} (C:Cycles A I) (a b c:A) :
    (normalize C a).finish b=c ↔ ∃ i,
      (none,some b)∈closed (C.row i) (C.nonempty i) ∧
      (some c,none)∈closed (C.row i) (C.nonempty i) := by
  let e:=ofBij (start C a) (start_bij C a)
  change finish C a (e.inv b)=c ↔ _
  constructor
  · intro h
    refine ⟨e.inv b, (start_iff C a b _).2 (e.right b).symm,?_⟩
    exact (finish_iff C a c _).2 h.symm
  · intro ⟨i,hb,hc⟩
    have Hb := (start_iff C a b i).1 hb
    have Hc := (finish_iff C a c i).1 hc
    change b=e.to i at Hb
    rw [Hb,e.left,←Hc]

theorem relabel_edge {A B I:Type} (C:Cycles A I) (e:Iso (Option A) (Option B))
    (i:I) (a b:Option B) :
    (a,b)∈closed ((relabelCycles C e).row i) ((relabelCycles C e).nonempty i) ↔
      (e.inv a,e.inv b)∈closed (C.row i) (C.nonempty i) := by
  change (a,b)∈closed ((C.row i).map e.to) (by simp [C.nonempty i]) ↔ _
  rw [closed_map e.to _ (C.nonempty i)]
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hm,he⟩:=List.mem_map.mp h
    have hx : x=e.inv a := (toBij e).1 ((congrArg Prod.fst he).trans (e.right a).symm)
    have hy : y=e.inv b := (toBij e).1 ((congrArg Prod.snd he).trans (e.right b).symm)
    rwa [hx,hy] at hm
  · intro h
    exact List.mem_map.mpr ⟨(e.inv a,e.inv b),h,by simp [e.right]⟩

theorem reroot_endpoint {A:Type} (P:System A) (a b c:A) :
    (reroot P a).finish b=c ↔ ∃ i,
      (some a,(swapRoot a).inv (some b))∈Augment.edges P i ∧
      ((swapRoot a).inv (some c),some a)∈Augment.edges P i := by
  unfold reroot
  rw [normalize_endpoint]
  have H : (swapRoot a).inv none=some a := by
    classical
    simp [swapRoot]
  constructor
  · intro ⟨i,hb,hc⟩
    refine ⟨i,?_,?_⟩
    · have E:=(relabel_edge (fromSystem P) (swapRoot a) i none (some b)).1 hb
      rw [H] at E; exact E
    · have E:=(relabel_edge (fromSystem P) (swapRoot a) i (some c) none).1 hc
      rw [H] at E; exact E
  · intro ⟨i,hb,hc⟩
    refine ⟨i,?_,?_⟩
    · apply (relabel_edge (fromSystem P) (swapRoot a) i none (some b)).2
      rw [H]; exact hb
    · apply (relabel_edge (fromSystem P) (swapRoot a) i (some c) none).2
      rw [H]; exact hc

end Reroot
#print axioms Reroot.reroot_endpoint
#print axioms Reroot.reroot
#print axioms Reroot.normalize_endpoint
#print axioms Reroot.normalize
#print axioms Reroot.root_row
