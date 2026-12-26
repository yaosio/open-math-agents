import QuaternaryCross
import QuaternaryBoundaryClass
namespace QuaternaryAllColor
open Equiv Equiv.Perm QuaternaryRegister QuaternaryDelta QuaternarySpineEdges QuaternaryPatternLocal QuaternaryShort QuaternaryProfiles QuaternaryBoundaryEdges QuaternaryCodes QuaternaryPattern QuaternarySpineSafe QuaternaryCross QuaternaryBoundarySeed QuaternaryBoundaryClass QuaternaryCoreClassify QuaternaryCoreExceptions QuaternaryColorAssign QuaternaryForced QuaternaryMarker QuaternaryGreedy QuaternaryFixed
set_option maxHeartbeats 0

def Extra {n:Nat} (s:State n) (c:Fin 4):Prop:=SpineWant s c∨BoundaryWant s c

theorem boundary_binary {n:Nat} (hn:8≤n) {s t:State n} {c:Fin 4} (H:BoundaryWant s c)
    (E:(F n).SameCycle s t) (ht:BinaryRep t):c=3:=by
  obtain ⟨b,hb,hc⟩:=boundary_to_bword hn H
  obtain ⟨r,hr⟩:=(hb.symm.trans E).exists_nat_pow_eq
  let k:=r%(n+1)
  let q:Fin 4:=⟨(r/(n+1))%4,Nat.mod_lt _ (by decide)⟩
  have T:t=phase n b k q:=hr.symm.trans (pow_form (bWord n b) r)
  rw [T] at ht
  have F:=phase_facts hn b k (Nat.mod_lt _ (by omega)) q (binary_admissible ht)
  rw [hc]
  exact F.1 ht

theorem boundary_marker {n:Nat} (hn:8≤n) {s t:State n} {c:Fin 4} (H:BoundaryWant s c)
    (E:(F n).SameCycle s t) {j:Fin (n+1)} (ht:Mark t j):c=markColor t j:=by
  obtain ⟨b,hb,hc⟩:=boundary_to_bword hn H
  obtain ⟨r,hr⟩:=(hb.symm.trans E).exists_nat_pow_eq
  let k:=r%(n+1)
  let q:Fin 4:=⟨(r/(n+1))%4,Nat.mod_lt _ (by decide)⟩
  have T:t=phase n b k q:=hr.symm.trans (pow_form (bWord n b) r)
  rw [T] at ht ⊢
  have F:=phase_facts hn b k (Nat.mod_lt _ (by omega)) q (marker_admissible ht)
  rw [hc]
  exact F.2 j ht

theorem all_consistent {n:Nat} (hn:8≤n):
    Consistent (QuaternarySevenCore.spec n (by omega)) Extra:=by
  apply consistency (by omega)
  · intro s hs c A t E B
    rcases A with A|A
    · exact False.elim (spine_want_no_binary hn A E B)
    · exact boundary_binary hn A E B
  · intro s hs c A t j E M
    rcases A with A|A
    · exact False.elim (spine_want_no_marker hn A E j M)
    · exact boundary_marker hn A E M
  · intro s hs c A t d E B
    rcases A with A|A <;> rcases B with B|B
    · exact spine_want_unique hn A B E
    · exact False.elim (spine_boundary_disjoint hn A B E)
    · exact False.elim (spine_boundary_disjoint hn B A E.symm)
    · exact boundary_unique hn A B E

noncomputable def depth (n:Nat) (hn:8≤n):State n→Fin 4:=color (QuaternarySevenCore.spec n (by omega)) Extra

theorem depth_boundary {n:Nat} (hn:8≤n) {s:State n} {c:Fin 4} (H:BoundaryWant s c):
    depth n hn s=c:=color_spec (all_consistent hn) (boundary_noncore hn H)
      ⟨s,SameCycle.rfl,Or.inr (Or.inr (Or.inr H))⟩

theorem depth_spine {n:Nat} (hn:8≤n) {s:State n} {c:Fin 4} (H:SpineWant s c):
    depth n hn s=c:=color_spec (all_consistent hn) (spine_noncore hn H)
      ⟨s,SameCycle.rfl,Or.inr (Or.inr (Or.inl H))⟩

theorem depth_bword {n:Nat} (hn:8≤n) (b:Fin 17):depth n hn (bWord n b)=bColor b:=
  depth_boundary hn (bword_want hn b)

theorem depth_binary {n:Nat} (hn:8≤n) {s:State n} (hs:s∉QuaternarySevenCore.core n) (H:BinaryRep s):
    depth n hn s=3:=color_spec (all_consistent hn) hs ⟨s,SameCycle.rfl,Or.inl ⟨H,rfl⟩⟩

theorem depth_stable {n:Nat} (hn:8≤n) :
    ∀ s∉QuaternarySevenCore.core n,depth n hn (F n s)=depth n hn s:=color_stable (all_consistent hn)

theorem depth_safe {n:Nat} (hn:8≤n) : ∀ s,Safe s (depth n hn s):=color_safe (all_consistent hn)
end QuaternaryAllColor
#print axioms QuaternaryAllColor.all_consistent
