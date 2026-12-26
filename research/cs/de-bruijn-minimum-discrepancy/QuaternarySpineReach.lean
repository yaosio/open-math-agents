import QuaternaryBoundaryReach
namespace QuaternarySpineReach
open Equiv Equiv.Perm QuaternaryRegister QuaternaryDelta QuaternarySpineEdges QuaternaryPatternLocal QuaternaryShort QuaternaryProfiles QuaternaryBoundaryEdges QuaternaryCodes QuaternarySevenIndex QuaternarySevenCore QuaternaryPattern QuaternarySpineSafe QuaternaryCross QuaternaryBoundarySeed QuaternaryBoundaryClass QuaternaryCoreClassify QuaternaryCoreExceptions QuaternaryColorAssign QuaternaryForced QuaternaryMarker QuaternaryGreedy QuaternaryFixed QuaternaryAllColor QuaternaryRoots QuaternarySort QuaternaryBoundaryReach QuaternaryEditReach
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem sorted_rep {n w:Nat} (hw:0<w) (hwn:w≤n):BinaryRep (sortedWord n w):=by
  refine ⟨?_,?_,⟨0,?_⟩⟩
  · intro i
    unfold sortedWord
    split <;> simp
  · simp [sortedWord,show ¬n<w by omega]
  · simp [sortedWord,hw]

theorem sorted_noncore {n w:Nat} (hn:8≤n) (hw:0<w) (hwn:w<n):
    sortedWord n w∉core n := by
  intro H
  rcases binary_class hn (sorted_rep hw (by omega)) H with E|E|E|E
  · have J:=congrFun E (0:Fin (n+1))
    simp [sortedWord,rep,hw,show 0≠n-1 by omega] at J
  · have J:=congrFun E (⟨w,by omega⟩:Fin (n+1))
    simp [sortedWord,rep,show w≠n by omega] at J
  · have J:=congrFun E (0:Fin (n+1))
    simp [sortedWord,rep,hw,show 0≠n-2 by omega] at J
  · have J:=congrFun E (0:Fin (n+1))
    simp [sortedWord,rep,hw] at J

theorem sorted_n_core {n:Nat} (hn:8≤n):sortedWord n n∈core n:=by
  have E:word (4,1,(0:Fin (n+1)))=sortedWord n n:=by
    funext i
    simp [word,translateQ,seed,sortedWord]
    have hi:=i.isLt
    by_cases H:i.val=n
    · simp [H]
    · simp [H,show i.val<n by omega]
  rw [←E]
  exact word_mem _

def SpReached {n:Nat} (hn:8≤n) (g:Fin 3) (v:Nat):Prop :=
  ∃ s,delta s=spineD n g v∧Reached hn s

theorem spine_state {n v:Nat} (hn:8≤n) {s:State n} {g:Fin 3}
    (H:spineRange n g v) (E:delta s=spineD n g v):
    SpineWant s (spineColor g v):=⟨g,v,0,H,by simpa using E,rfl⟩

theorem advance {n v:Nat} (hn:8≤n) {s:State n} (hs:s∉core n) (R:Reached hn s)
    (g:Fin 3) (hR:spineRange n g v) (i:Fin (n+1)) (e:Fin 4) (r:Nat)
    (H:(QuaternaryDelta.R n^r) (editAt (delta s) i e)=spineD n g v)
    (HC:QuaternaryAllColor.depth n hn s-spineColor g v=e):SpReached hn g v:=by
  let t:State n:=(F n^r) (changeAt s i e)
  have E:delta t=spineD n g v:=by
    unfold t
    rw [delta_rotate (by omega),QuaternarySupport.delta_edit (by omega),H]
  have Ts:=spine_state hn hR E
  have ht:t∉core n:=spine_noncore hn Ts
  have C:=depth_spine hn Ts
  refine ⟨t,E,?_⟩
  apply reach_delta (by omega) (depth_stable hn) hs ht
  · rw [E,H]
  · rwa [C]
  · exact R

theorem advance_spine {n v w:Nat} (hn:8≤n) (a b:Fin 3)
    (ha:spineRange n a v) (hb:spineRange n b w)
    (R:SpReached hn a v) (i:Fin (n+1)) (e:Fin 4) (r:Nat)
    (H:(QuaternaryDelta.R n^r) (editAt (spineD n a v) i e)=spineD n b w)
    (HC:spineColor a v-spineColor b w=e):SpReached hn b w:=by
  obtain ⟨s,E,Rs⟩:=R
  have Ts:=spine_state hn ha E
  apply advance hn (spine_noncore hn Ts) Rs b hb i e r
  · rw [E,H]
  · rw [depth_spine hn Ts,HC]

theorem advance_from_sorted {n w v:Nat} (hn:8≤n) (hw:0<w) (hwn:w<n)
    (R:Reached hn (sortedWord n w)) (g:Fin 3) (hg:spineRange n g v)
    (i:Fin (n+1)) (e:Fin 4) (r:Nat)
    (H:(QuaternaryDelta.R n^r) (editAt (baseD n w) i e)=spineD n g v)
    (HC:(3:Fin 4)-spineColor g v=e):SpReached hn g v:=by
  have hS:=sorted_noncore hn hw hwn
  apply advance hn hS R g hg i e r
  · rw [delta_sorted hn hw (by omega),H]
  · rw [depth_binary hn hS (sorted_rep hw (by omega)),HC]

theorem finish_spine {n w v:Nat} (hn:8≤n) (hw:0<w) (hwn:w<n)
    (g:Fin 3) (hg:spineRange n g v) (R:SpReached hn g v) (i:Fin (n+1)) (e:Fin 4) (r:Nat)
    (H:(QuaternaryDelta.R n^r) (editAt (spineD n g v) i e)=baseD n w)
    (HC:spineColor g v-(3:Fin 4)=e):Reached hn (sortedWord n w):=by
  obtain ⟨s,E,Rs⟩:=R
  have Ts:=spine_state hn hg E
  have hT:=sorted_noncore hn hw hwn
  apply reach_delta (by omega) (depth_stable hn) (spine_noncore hn Ts) hT
  · rw [delta_sorted hn hw (by omega),E,H]
  · rw [depth_spine hn Ts,depth_binary hn hT (sorted_rep hw (by omega)),HC]
  · exact Rs

theorem periodic_spine {n w:Nat} (hn:8≤n) (hw:3≤w) (hwn:w≤n-3)
    (R:Reached hn (sortedWord n w)):Reached hn (sortedWord n (w+1)):=by
  have A:spineRange n 0 w:=by simp [spineRange];omega
  have A1:spineRange n 0 (w+1):=by simp [spineRange];omega
  have A2:spineRange n 0 (w+2):=by simp [spineRange];omega
  have B:spineRange n 1 w:=by simp [spineRange,hw,hwn]
  by_cases M:w%3=0
  · have C:spineColor 0 w=2:=by simp [spineColor,M]
    have C1:spineColor 0 (w+1)=1:=by simp [spineColor,show (w+1)%3=1 by omega,show (w+1)%3≠0 by omega]
    have C2:spineColor 0 (w+2)=0:=by simp [spineColor,show (w+2)%3≠0 by omega,show (w+2)%3≠1 by omega]
    have S0:=advance_from_sorted hn (by omega) (by omega) R 0 A 0 1 0 (by simpa using startA hn hw hwn) (by rw [C];decide)
    have S1:=advance_spine hn 0 0 A A1 S0 (pos n w (by omega)) 1 0 (by simpa using shiftA hn hw (by omega))
      (by rw [C,C1];decide)
    have S2:=advance_spine hn 0 0 A1 A2 S1 (pos n (w+1) (by omega)) 1 0 (by simpa using shiftA hn (by omega) (by omega))
      (by rw [C1,C2];decide)
    exact finish_spine hn (by omega) (by omega) 0 A2 S2 0 1 1 (endA hn hw hwn) (by rw [C2];decide)
  · have C:spineColor 1 w=0:=by simp [spineColor,M]
    have S0:=advance_from_sorted hn (by omega) (by omega) R 1 B (pos n w (by omega)) 3 0 (by simpa using startB hn hw hwn) (by rw [C];decide)
    have w4:4≤w:=by omega
    have B':spineRange n 1 (w-1):=by simp [spineRange];omega
    have C':spineRange n 2 (w-1):=by simp [spineRange];omega
    have Cw:spineRange n 2 w:=by simp [spineRange,hw,hwn]
    by_cases M1:w%3=1
    · have D:spineColor 1 (w-1)=2:=by simp [spineColor,show (w-1)%3=0 by omega]
      have D1:spineColor 2 (w-1)=1:=by simp [spineColor,show (w-1)%3≠2 by omega]
      have S1:=advance_spine hn 1 1 B B' S0 0 2 1 (shiftBC hn w4 hwn 1 (by decide)) (by rw [C,D];decide)
      have S2:=advance_spine hn 1 2 B' C' S1 (pos n (w-1+1) (by omega)) 1 0
        (by simpa using BC hn (by omega:3≤w-1) (by omega:w-1≤n-3)) (by rw [D,D1];decide)
      apply finish_spine hn (by omega) (by omega) 2 C' S2 (pos n (w-1) (by omega)) 2 0 _ (by rw [D1];decide)
      rw [pow_zero,Equiv.Perm.one_apply,endC hn (by omega) (by omega),show w-1+2=w+1 by omega]
    · have D:spineColor 2 w=3:=by simp [spineColor,show w%3=2 by omega]
      have D1:spineColor 2 (w-1)=1:=by simp [spineColor,show (w-1)%3≠2 by omega]
      have S1:=advance_spine hn 1 2 B Cw S0 (pos n (w+1) (by omega)) 1 0 (by simpa using BC hn hw hwn) (by rw [C,D];decide)
      have S2:=advance_spine hn 2 2 Cw C' S1 0 2 1 (shiftBC hn w4 hwn 2 (by decide)) (by rw [D,D1];decide)
      apply finish_spine hn (by omega) (by omega) 2 C' S2 (pos n (w-1) (by omega)) 2 0 _ (by rw [D1];decide)
      rw [pow_zero,Equiv.Perm.one_apply,endC hn (by omega) (by omega),show w-1+2=w+1 by omega]

theorem all_sorted {n:Nat} (hn:8≤n) (w:Nat) (hw:0<w) (hwn:w≤n):Reached hn (sortedWord n w):=by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases H:w≤3
    · exact base_small hn w hw H
    · by_cases Hn:w=n
      · subst w;exact Reach.core _ (sorted_n_core hn)
      · by_cases H1:w=n-1
        · subst w;exact base_n1 hn
        · have J:Reached hn (sortedWord n (w-1)):=ih _ (by omega) (by omega) (by omega)
          have K:=periodic_spine hn (w:=w-1) (by omega) (by omega) J
          rwa [show w-1+1=w by omega] at K
end QuaternarySpineReach
#print axioms QuaternarySpineReach.all_sorted
