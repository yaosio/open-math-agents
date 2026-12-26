import QuaternarySpineReach
namespace QuaternaryAllReach
open Equiv Equiv.Perm QuaternaryRegister QuaternaryDelta QuaternarySpineEdges QuaternaryPatternLocal QuaternaryShort QuaternaryProfiles QuaternaryBoundaryEdges QuaternaryCodes QuaternarySevenIndex QuaternarySevenCore QuaternaryPattern QuaternarySpineSafe QuaternaryCross QuaternaryBoundarySeed QuaternaryBoundaryClass QuaternaryCoreClassify QuaternaryCoreExceptions QuaternaryColorAssign QuaternaryForced QuaternaryMarker QuaternaryMarkerUnique QuaternaryGreedy QuaternaryFixed QuaternaryAllColor QuaternaryRoots QuaternarySort QuaternaryBoundaryReach QuaternarySpineReach QuaternaryEditReach QuaternaryNormalize QuaternaryConnectivity QuaternaryExtension N2Block
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem all_binary {n:Nat} (hn:8≤n) (s:State n) (H:BinaryRep s):Reached hn s:=by
  apply normalization (fun s=>Reached hn s) (all_sorted hn) _ s H
  intro t ht A
  by_cases HC:t∈core n
  · exact Or.inl (Reach.core t HC)
  · obtain ⟨i,A⟩:=A
    have H1:=first_outside hn ht A HC
    have HZ:=swap_outside hn ht A HC
    by_cases H2:secondMarker t i A.lt∈core n
    · left
      rw [second_core_exception hn ht A H2]
      exact exceptionA_reached hn
    · by_cases HD:dense (secondMarker t i A.lt)
      · left
        rw [dense_exception hn ht A HD]
        exact exceptionB_reached hn
      · right
        refine ⟨i,A,?_⟩
        intro R
        exact normalization_step (all_consistent hn) ht A HC H1 H2 HZ HD R

theorem all_nonfree {n:Nat} (hn:8≤n) (s:State n) (H:¬Free s):Reached hn s:=by
  by_cases HC:s∈core n
  · exact Reach.core s HC
  · obtain ⟨t,ht,hb⟩:=nonfree_binary (D:=spec n (by omega)) HC H
    exact Reach.orbit (all_binary hn t hb) ht.symm

theorem full_inv {n:Nat} (hn:8≤n): ∃ (p:Perm (State n)) (d:State n→Fin 4),QuaternaryFinal.Inv p d := by
  apply finish_from_fixed (spec n (by omega)) (QuaternaryAllColor.depth n hn)
  · intro x hx;exact color_core _ _ _ hx
  · exact depth_stable hn
  · exact depth_safe hn
  · exact all_nonfree hn
  · intro S H Hstable Hclosed
    apply regular_connected hn S
    · intro s hs;exact H _ (Reach.core s hs)
    · exact ⟨bWord n 0,H _ (all_boundary hn 0),boundary_noncore hn (bword_want hn 0)⟩
    · exact Hstable
    · exact Hclosed

theorem result_large {n:Nat} (hn:9≤n):
    ∃ w:Nat→Fin 4,IsDeBruijn n 4 w ∧ ∀ s L (a b:Fin 4),L ≤ 4^n → occ w a s L ≤ occ w b s L + n:=by
  have E:n-1+1=n:=by omega
  obtain ⟨p,d,I⟩:=full_inv (n:=n-1) (by omega)
  have H:=QuaternaryFinal.theorem_of_cycle I
  obtain ⟨w, hdb, hb⟩ := H
  refine ⟨w, E ▸ hdb, ?_⟩
  intro s L a b hL
  have J := hb s L a b (by simpa only [E] using hL)
  omega
end QuaternaryAllReach
#print axioms QuaternaryAllReach.result_large
