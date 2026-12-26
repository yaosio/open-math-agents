import N2Latins
import IsoCore
import CyclicOrder

namespace IndexedCycle
open IsoCore BuildAlternating LatinProlong PathDouble CycleSplice

def transportRow {A B:Type} (e:Iso A B) (O:CyclicOrder A) (b:B) :=
  (O.row (e.inv b)).map e.to

theorem transport_arcs {A B:Type} (e:Iso A B) (O:CyclicOrder A) (s a b:B) :
    (a,b)∈chain (transportRow e O s) ↔ (e.inv a,e.inv b)∈chain (O.row (e.inv s)) := by
  unfold transportRow
  rw [chain_map]
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hm,he⟩ := List.mem_map.mp h
    have hx : x=e.inv a := by
      have H := congrArg Prod.fst he
      exact (toBij e).1 (H.trans (e.right a).symm)
    have hy : y=e.inv b := by
      have H := congrArg Prod.snd he
      exact (toBij e).1 (H.trans (e.right b).symm)
    rwa [hx,hy] at hm
  · intro h
    exact List.mem_map.mpr ⟨(e.inv a,e.inv b),h,by simp [e.right]⟩

def transport {A B:Type} (e:Iso A B) (O:CyclicOrder A) : CyclicOrder B where
  next:=conj e O.next
  prev:=conj e O.prev
  left:=by intro a; simp [conj,e.left,e.right,O.left]
  right:=by intro a; simp [conj,e.left,e.right,O.right]
  row:=transportRow e O
  head:=by intro a; simp [transportRow,List.head?_map,O.head,e.right]
  last:=by intro a; simp [transportRow,List.getLast?_map,O.last,conj]
  nodup:=fun a=>List.Pairwise.map e.to (fun _ _ h H=>h ((toBij e).1 H)) (O.nodup _)
  full:=by
    intro a b
    exact List.mem_map.mpr ⟨e.inv b,O.full _ _,e.right b⟩
  arcs:=by
    intro s a b
    rw [transport_arcs,O.arcs]
    constructor
    · intro ⟨h1,h2⟩
      refine ⟨?_,?_⟩
      · intro h
        apply h1
        rw [h,conj,e.left]
      · rw [←e.right b,h2]
        rfl
    · intro ⟨h1,h2⟩
      refine ⟨?_,?_⟩
      · intro h
        apply h1
        rw [←e.right a,h]
        rfl
      · rw [h2,conj,e.left]

def indexed {A:Type} (m:Nat) (hm:1<m) (e:Iso (Fin m) A) : CyclicOrder A :=
  transport e (CyclicOrder.build m hm)

theorem next_index {A:Type} (m:Nat) (hm:1<m) (e:Iso (Fin m) A) (i:Fin m) :
    (indexed m hm e).next (e.to i) = e.to (CyclicOrder.next hm i) := by
  simp [indexed,transport,conj,e.left,CyclicOrder.build]

theorem prev_index {A:Type} (m:Nat) (hm:1<m) (e:Iso (Fin m) A) (i:Fin m) :
    (indexed m hm e).prev (e.to i) = e.to (CyclicOrder.prev hm i) := by
  simp [indexed,transport,conj,e.left,CyclicOrder.build]

theorem next_ne {A:Type} (m:Nat) (hm:1<m) (e:Iso (Fin m) A) (a:A) :
    (indexed m hm e).next a ≠ a := by
  intro h
  rw [←e.right a,next_index] at h
  have H := (toBij e).1 h
  exact N2Latins.shift_ne hm _ H

end IndexedCycle

#print axioms IndexedCycle.indexed
#print axioms IndexedCycle.next_ne
