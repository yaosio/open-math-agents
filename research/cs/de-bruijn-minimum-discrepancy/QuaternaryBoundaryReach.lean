import QuaternaryRoots
namespace QuaternaryBoundaryReach
open Equiv Equiv.Perm QuaternaryRegister QuaternaryDelta QuaternarySpineEdges QuaternaryPatternLocal QuaternaryShort QuaternaryProfiles QuaternaryBoundaryEdges QuaternaryCodes QuaternarySevenIndex QuaternarySevenCore QuaternaryPattern QuaternarySpineSafe QuaternaryCross QuaternaryBoundarySeed QuaternaryBoundaryClass QuaternaryCoreClassify QuaternaryCoreExceptions QuaternaryColorAssign QuaternaryForced QuaternaryMarker QuaternaryGreedy QuaternaryFixed QuaternaryAllColor QuaternaryRoots QuaternarySort
set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev Reached {n:Nat} (hn:8≤n) (s:State n):Prop :=
  Reach (spec n (by omega)) (QuaternaryAllColor.depth n hn) s

theorem boundary_edge {n:Nat} (hn:8≤n) (a b:Fin 17) (i:Fin (n+1)) (e:Fin 4) (r:Nat)
    (H:(R n^r) (editAt (tailD n (bCode a)) i e)=tailD n (bCode b))
    (C:bColor a-bColor b=e) (ha:Reached hn (bWord n a)):Reached hn (bWord n b):=by
  apply reach_delta (i:=i) (e:=e) (r:=r) (by omega) (depth_stable hn) (boundary_noncore hn (bword_want hn a))
    (boundary_noncore hn (bword_want hn b)) _ _ ha
  · rw [bword_delta hn,bword_delta hn,H]
  · rw [depth_bword hn,depth_bword hn,C]

theorem all_boundary {n:Nat} (hn:8≤n) (b:Fin 17):Reached hn (bWord n b):=by
  have R0:=root0 hn
  have R1:=root1 hn
  have R6:=root6 hn
  have R12:=root12 hn
  have R2:=boundary_edge hn 1 2 (pos n (n-4) (by omega)) 2 0 (edge_1_0 hn) (by decide) R1
  have R3:=boundary_edge hn 2 3 (pos n (n-1) (by omega)) 1 n (edge_1_1 hn) (by decide) R2
  have R4:=boundary_edge hn 3 4 (pos n (n-2) (by omega)) 1 0 (edge_1_2 hn) (by decide) R3
  have R5:=boundary_edge hn 4 5 (pos n (n-1) (by omega)) 2 n (edge_1_3 hn) (by decide) R4
  have R7:=boundary_edge hn 6 7 (pos n n (by omega)) 2 1 (edge_2_0 hn) (by decide) R6
  have R8:=boundary_edge hn 7 8 (pos n (n-4) (by omega)) 2 0 (edge_2_1 hn) (by decide) R7
  have R9:=boundary_edge hn 8 9 (pos n (n-3) (by omega)) 3 0 (edge_2_2 hn) (by decide) R8
  have R10:=boundary_edge hn 9 10 (pos n (n-1) (by omega)) 2 n (edge_2_3 hn) (by decide) R9
  have R11:=boundary_edge hn 6 11 (pos n (n-1) (by omega)) 1 0 (edge_3_0 hn) (by decide) R6
  have R13:=boundary_edge hn 12 13 (pos n (n-4) (by omega)) 2 0 (edge_4_0 hn) (by decide) R12
  have R14:=boundary_edge hn 12 14 (pos n (n-3) (by omega)) 2 0 (edge_5_0 hn) (by decide) R12
  have R15:=boundary_edge hn 14 15 (pos n (n-4) (by omega)) 3 0 (edge_5_1 hn) (by decide) R14
  have R16:=boundary_edge hn 15 16 (pos n (n-3) (by omega)) 1 0 (edge_5_2 hn) (by decide) R15
  fin_cases b <;> first | assumption | contradiction

theorem reached_phase {n:Nat} (hn:8≤n) (b:Fin 17) (r:Nat) (q:Fin 4):
    Reached hn (phase n b r q):=by
  apply Reach.orbit (all_boundary hn b)
  unfold phase
  exact SameCycle.rfl.pow_right.trans (translate_cycle _ _)

theorem base_small {n:Nat} (hn:8≤n) (w:Nat) (hw:0<w) (H:w≤3):
    Reached hn (sortedWord n w) := by
  obtain E|E|E: w=1∨w=2∨w=3:=by omega
  all_goals subst w
  · have J:sortedWord n 1=phase n 0 (n-1) 3:=by
      funext i
      unfold phase
      rw [shift_at (bWord n 0) (n-1) (by omega) 3]
      unfold bWord tailD sortedWord
      simp only [bSeed,Fin.val_mk,List.length_cons,List.length_nil,Nat.reduceAdd]
      have hi:=i.isLt
      by_cases A:i.val=0 <;> by_cases B:i.val=1 <;> (try omega)
      all_goals simp [A,B]
      all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch:=omega) only [idxLeft,idxWrap,idxWrap0,idx,Nat.sub_sub,Nat.add_assoc,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide
    rw [J];exact reached_phase hn 0 _ _
  · have J:sortedWord n 2=phase n 5 (n-2) 3:=by
      funext i
      unfold phase
      rw [shift_at (bWord n 5) (n-2) (by omega) 3]
      unfold bWord tailD sortedWord
      simp only [bSeed,Fin.val_mk,List.length_cons,List.length_nil,Nat.reduceAdd]
      have hi:=i.isLt
      by_cases A:i.val=0 <;> by_cases B:i.val=1 <;> by_cases C:i.val=2 <;> (try omega)
      all_goals simp [A,B,C]
      all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch:=omega) only [idxLeft,idxWrap,idxWrap0,idx,Nat.sub_sub,Nat.add_assoc,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide
    rw [J];exact reached_phase hn 5 _ _
  · have J:sortedWord n 3=phase n 10 (n-3) 3:=by
      funext i
      unfold phase
      rw [shift_at (bWord n 10) (n-3) (by omega) 3]
      unfold bWord tailD sortedWord
      simp only [bSeed,Fin.val_mk,List.length_cons,List.length_nil,Nat.reduceAdd]
      have hi:=i.isLt
      by_cases A:i.val=0 <;> by_cases B:i.val=1 <;> by_cases C:i.val=2 <;> by_cases D:i.val=3 <;> (try omega)
      all_goals simp [A,B,C,D]
      all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch:=omega) only [idxLeft,idxWrap,idxWrap0,idx,Nat.sub_sub,Nat.add_assoc,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide
    rw [J];exact reached_phase hn 10 _ _

theorem base_n1 {n:Nat} (hn:8≤n):Reached hn (sortedWord n (n-1)):=by
  have J:sortedWord n (n-1)=phase n 11 n 0:=by
    funext i
    unfold phase
    rw [shift_at (bWord n 11) n (by omega) 0]
    unfold bWord tailD sortedWord
    simp only [bSeed,Fin.val_mk,List.length_cons,List.length_nil,Nat.reduceAdd]
    have hi:=i.isLt
    by_cases A:i.val=0 <;> by_cases B:i.val=n <;> by_cases C:i.val=n-1 <;> by_cases D:i.val=n-2 <;> (try omega)
    all_goals simp [A,B,C,D]
    all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch:=omega) only [idxLeft,idxWrap,idxWrap0,idx,Nat.sub_sub,Nat.add_assoc,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide
  rw [J];exact reached_phase hn 11 _ _

theorem exceptionA_reached {n:Nat} (hn:8≤n):Reached hn (exceptionA n):=by
  have J:exceptionA n=phase n 13 n 0:=by
    funext i
    unfold phase
    rw [shift_at (bWord n 13) n (by omega) 0]
    unfold bWord tailD exceptionA
    simp only [bSeed,Fin.val_mk,List.length_cons,List.length_nil,Nat.reduceAdd]
    have hi:=i.isLt
    by_cases A:i.val=0 <;> by_cases B:i.val=n <;> by_cases C:i.val=n-1 <;> by_cases D:i.val=n-2 <;>
      by_cases E:i.val=n-3 <;> by_cases F:i.val=n-4 <;> (try omega)
    all_goals simp [A,B,C,D,E,F]
    all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch:=omega) only [idxLeft,idxWrap,idxWrap0,idx,Nat.sub_sub,Nat.add_assoc,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide
  rw [J];exact reached_phase hn 13 _ _

theorem exceptionB_reached {n:Nat} (hn:8≤n):Reached hn (exceptionB n):=by
  have J:exceptionB n=phase n 16 n 0:=by
    funext i
    unfold phase
    rw [shift_at (bWord n 16) n (by omega) 0]
    unfold bWord tailD exceptionB
    simp only [bSeed,Fin.val_mk,List.length_cons,List.length_nil,Nat.reduceAdd]
    have hi:=i.isLt
    by_cases A:i.val=0 <;> by_cases B:i.val=n <;> by_cases C:i.val=n-1 <;> by_cases D:i.val=n-2 <;>
      by_cases E:i.val=n-3 <;> (try omega)
    all_goals simp [A,B,C,D,E]
    all_goals (try split_ifs) <;> (try omega) <;> (try simp (disch:=omega) only [idxLeft,idxWrap,idxWrap0,idx,Nat.sub_sub,Nat.add_assoc,Nat.reduceAdd,Nat.reduceSub]) <;> (try omega) <;> decide
  rw [J];exact reached_phase hn 16 _ _
end QuaternaryBoundaryReach
#print axioms QuaternaryBoundaryReach.all_boundary
