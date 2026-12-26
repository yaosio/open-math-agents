import QuaternaryCoreClassify
import QuaternaryNormalize
namespace QuaternaryCoreExceptions
open Equiv Equiv.Perm QuaternaryRegister QuaternaryGreedy QuaternaryExtension QuaternaryForced QuaternaryMarker QuaternaryMarkerUnique QuaternaryEditReach QuaternarySort QuaternaryNormalize QuaternaryColorAssign QuaternaryFixed QuaternaryCoreClassify
set_option maxHeartbeats 0

theorem binary_admissible {n:Nat} {s:State n} (h:BinaryRep s):Admissible s:=by
  refine ⟨h.2.1,?_,?_⟩
  · intro i
    rcases h.1 i with E|E <;> rw [E] <;> decide
  · intro i j E F
    rcases h.1 i with V|V <;> rw [V] at E <;> contradiction

theorem marker_admissible {n:Nat} {s:State n} {j:Fin (n+1)} (h:Mark s j):Admissible s:=by
  refine ⟨h.2.1,marker_not3 h,?_⟩
  intro i k hi hk
  exact (marker_unique_pos h hi).trans (marker_unique_pos h hk).symm

theorem binary_class {n:Nat} (hn:8≤n) {s:State n} (h:BinaryRep s) (H:s∈QuaternarySevenCore.core n):
    s=rep n 1∨s=rep n 3∨s=rep n 4∨s=rep n 6:=by
  obtain ⟨a,rfl⟩:=classify (by omega) s H (binary_admissible h)
  fin_cases a
  · obtain ⟨i,J⟩:=h.2.2
    simp [rep] at J
  · exact Or.inl rfl
  · have J:=h.1 ⟨n-1,by omega⟩
    simp [rep] at J
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · have J:=h.1 ⟨n-2,by omega⟩
    simp [rep,show n-2≠n by omega] at J
  · exact Or.inr (Or.inr (Or.inr rfl))
  · have J:=h.1 0
    simp [rep] at J
  · have J:=h.1 0
    simp [rep] at J

theorem marker_class {n:Nat} (hn:8≤n) {s:State n} {j:Fin (n+1)} (h:Mark s j) (H:s∈QuaternarySevenCore.core n):
    s=rep n 2∨s=rep n 5:=by
  obtain ⟨a,rfl⟩:=classify (by omega) s H (marker_admissible h)
  have J:=h.2.2.1
  fin_cases a
  · simp [rep] at J
  · simp [rep] at J; split_ifs at J <;> contradiction
  · exact Or.inl rfl
  · simp [rep] at J; split_ifs at J <;> contradiction
  · simp [rep] at J; split_ifs at J <;> contradiction
  · exact Or.inr rfl
  · simp [rep] at J; split_ifs at J <;> contradiction
  · have K:rep n 7 0=2:=by simp [rep]
    exact False.elim (h.1 (marker_unique_pos h K).symm)
  · have K:rep n 8 0=2:=by simp [rep]
    exact False.elim (h.1 (marker_unique_pos h K).symm)

theorem rep1_core {n:Nat} (hn:8≤n):rep n 1∈QuaternarySevenCore.core n:=by
  have E:QuaternarySevenIndex.word (1,0,(0:Fin (n+1)))=rep n 1:=by
    funext i;simp [QuaternarySevenIndex.word,QuaternarySevenIndex.seed,translateQ,rep]
  rw [←E]
  exact QuaternarySevenCore.word_mem _

theorem first_outside {n:Nat} (hn:8≤n) {s:State n} {i:Fin (n+1)} (h:BinaryRep s) (A:Adj s i)
    (hs:s∉QuaternarySevenCore.core n):firstMarker s i A.lt∉QuaternarySevenCore.core n:=by
  intro H
  let j:=right i A.lt
  have M:=first_mark h A
  rcases marker_class hn M H with E|E
  · have J:j.val=n-1:=by
      have K:=M.2.2.1
      rw [E] at K
      simp [rep] at K
      exact K
    have V:s=rep n 1:=by
      funext k
      by_cases K:k=j
      · subst k
        change s j=rep n 1 j
        have V:s j=1:=A.one
        rw [V];simp [rep,J]
      · have V:=congrFun E k
        change changeAt s j 1 k=rep n 2 k at V
        have K':k.val≠n-1:=by intro F;exact K (Fin.ext (F.trans J.symm))
        simp [changeAt,K,rep,K'] at V ⊢
        exact V
    exact hs (V ▸ rep1_core hn)
  · have J:j.val=n-2:=by
      have K:=M.2.2.1
      rw [E] at K
      simp [rep] at K
      split_ifs at K <;> first | contradiction | assumption
    have I:i.val=n-3:=by change i.val+1=n-2 at J;omega
    have V:=congrFun E i
    change changeAt s j 1 i=rep n 5 i at V
    have K:i≠j:=(right_ne i A.lt).symm
    simp [changeAt,K,A.zero,rep,I,show n-3≠n by omega,show n-3≠n-2 by omega] at V

def exceptionA (n:Nat):State n :=fun i=>if i.val=n-3∨i.val=n then 0 else 1
def exceptionB (n:Nat):State n :=fun i=>if i.val=n-2∨i.val=n then 0 else 1

theorem second_core_exception {n:Nat} (hn:8≤n) {s:State n} {i:Fin (n+1)}
    (h:BinaryRep s) (A:Adj s i) (H:secondMarker s i A.lt∈QuaternarySevenCore.core n):
    s=exceptionA n := by
  let j:=right i A.lt
  have M:=second_mark h A
  have Y:secondMarker s i A.lt i=1:=by simp [secondMarker,firstMarker,changeAt,(right_ne i A.lt).symm,A.zero]
  rcases marker_class hn M H with E|E
  · have J:j.val=n-1:=by
      have K:=M.2.2.1
      rw [E] at K
      simp [rep] at K
      exact K
    have I:i.val=n-2:=by change i.val+1=n-1 at J;omega
    rw [E] at Y
    simp [rep,I,show n-2≠n-1 by omega] at Y
  · have J:j.val=n-2:=by
      have K:=M.2.2.1
      rw [E] at K
      simp [rep] at K
      split_ifs at K <;> first | contradiction | assumption
    have I:i.val=n-3:=by change i.val+1=n-2 at J;omega
    funext k
    by_cases K:k=i
    · subst k
      simp [A.zero,exceptionA,I]
    · by_cases K':k=j
      · subst k
        change s j=exceptionA n j
        have V:s j=1:=A.one
        simp [V,exceptionA,J,show n-2≠n-3 by omega,show n-2≠n by omega]
      · have V:=congrFun E k
        change changeAt (changeAt s j 1) i 1 k=rep n 5 k at V
        have K1:k.val≠n-3:=fun F=>K (Fin.ext (F.trans I.symm))
        have K2:k.val≠n-2:=fun F=>K' (Fin.ext (F.trans J.symm))
        simpa [changeAt,K,K',rep,K1,K2,exceptionA] using V

theorem dense_exception {n:Nat} (hn:8≤n) {s:State n} {i:Fin (n+1)}
    (h:BinaryRep s) (A:Adj s i) (H:dense (secondMarker s i A.lt)):
    s=exceptionB n := by
  let j:=right i A.lt
  have M:=second_mark h A
  have J:j.val=n-1:=by
    have K:=H j
    rw [M.2.2.1] at K
    split_ifs at K <;> first | contradiction | assumption
  have I:i.val=n-2:=by change i.val+1=n-1 at J;omega
  funext k
  by_cases K:k=i
  · subst k
    simp [A.zero,exceptionB,I]
  · by_cases K':k=j
    · subst k
      change s j=exceptionB n j
      have V:s j=1:=A.one
      simp [V,exceptionB,J,show n-1≠n-2 by omega,show n-1≠n by omega]
    · have V:=H k
      change changeAt (changeAt s j 1) i 1 k=(if k.val=n then 0 else if k.val=n-1 then 2 else 1) at V
      have K1:k.val≠n-2:=fun F=>K (Fin.ext (F.trans I.symm))
      have K2:k.val≠n-1:=fun F=>K' (Fin.ext (F.trans J.symm))
      simpa [changeAt,K,K',K1,K2,exceptionB] using V

theorem swap_outside {n:Nat} (hn:8≤n) {s:State n} {i:Fin (n+1)}
    (h:BinaryRep s) (A:Adj s i) (hs:s∉QuaternarySevenCore.core n):
    swap01 s i∉QuaternarySevenCore.core n:=by
  intro H
  let j:=right i A.lt
  have Y:swap01 s i i=1:=by simp [swap01]
  have Z:swap01 s i j=0:=by
    have J:j≠i:=right_ne i A.lt
    simp [swap01,J,show j.val=i.val+1 from rfl]
  rcases binary_class hn (swap_rep h A) H with E|E|E|E
  · rw [E] at Y
    have I:i.val=n-1:=by simp [rep] at Y;exact Y
    have J:=right_notlast h A
    change i.val+1<n at J
    omega
  · rw [E] at Z
    have J:j.val≠n:=by have K:=right_notlast h A;change j.val<n at K;omega
    simp [rep,J] at Z
  · rw [E] at Y
    have I:i.val=n-2:=by simp [rep] at Y;exact Y
    have J:j.val=n-1:=by change i.val+1=n-1;omega
    have V:s=rep n 1:=by
      funext k
      by_cases K:k=i
      · subst k;simp [A.zero,rep,I,show n-2≠n-1 by omega]
      · by_cases K':k=j
        · subst k
          change s j=rep n 1 j
          have V:s j=1:=A.one
          simp [rep,J,V]
        · have F:=congrFun E k
          have K1:k.val≠n-2:=fun H=>K (Fin.ext (H.trans I.symm))
          have K2:k.val≠n-1:=fun H=>K' (Fin.ext (H.trans J.symm))
          have K3:k.val≠i.val+1:=fun H=>K' (Fin.ext H)
          simpa [swap01,K,K3,rep,K1,K2] using F
    exact hs (V ▸ rep1_core hn)
  · rw [E] at Z
    have J:j.val≠n:=by have K:=right_notlast h A;change j.val<n at K;omega
    have K:j.val≠0:=by change i.val+1≠0;omega
    simp [rep,J,K] at Z

end QuaternaryCoreExceptions
#print axioms QuaternaryCoreExceptions.swap_outside
#print axioms QuaternaryCoreExceptions.second_core_exception
