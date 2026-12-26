import QuaternaryBoundarySeed
namespace QuaternaryCross
open Equiv Equiv.Perm QuaternaryRegister QuaternaryDelta QuaternarySpineEdges QuaternaryPatternLocal QuaternaryShort QuaternaryProfiles QuaternaryBoundaryEdges QuaternaryCodes QuaternarySevenIndex QuaternaryPattern QuaternarySpineSafe
set_option maxHeartbeats 0

def codeCounts (xs:List (Fin 4)):Nat×Nat×Nat:=(shortProfile xs 1,shortProfile xs 2,shortProfile xs 3)
def spineCounts (g:Fin 3):Nat×Nat×Nat:=if g=0 then (3,0,0) else if g=1 then (0,2,1) else (1,3,0)

theorem code_counts {n:Nat} (hn:8≤n) (xs:List (Fin 4)) (H:Short xs):
    counts (prefixD n xs)=codeCounts xs:=by
  have h:xs.length≤n+1:=by have J:=H.2.1;omega
  unfold counts codeCounts
  rw [short_profile xs h 1 (by decide),short_profile xs h 2 (by decide),short_profile xs h 3 (by decide)]

theorem spine_counts {n v:Nat} (hn:8≤n) (g:Fin 3) (H:spineRange n g v):
    counts (spineD n g v)=spineCounts g:=spine_profiles hn g H

theorem core_matching (g:Fin 3) (b:Fin 7):
    codeCounts (coreCode b)=spineCounts g→g=1∧b=2:=by fin_cases g <;> fin_cases b <;> decide

theorem boundary_matching (g:Fin 3) (b:Fin 17):
    codeCounts (bCode b)=spineCounts g→
      (g=0∧b=6)∨(g=1∧(b=4∨b=9))∨(g=2∧(b=3∨b=15)):=by
  fin_cases g <;> fin_cases b <;> decide

def Pair {n:Nat} (s:State n) (i:Fin (n+1)) (a b:Fin 4):Prop:=s i=a∧s (i+1)=b
def Triple {n:Nat} (s:State n) (i:Fin (n+1)) (a b c:Fin 4):Prop:=s i=a∧s (i+1)=b∧s (i+2)=c

theorem pair_rotate {n:Nat} (s:State n) (r:Nat) (i:Fin (n+1)) (a b:Fin 4):
    Pair ((R n^r) s) i a b↔Pair s (i+⟨r%(n+1),Nat.mod_lt _ (by omega)⟩) a b:=by
  let t:Fin (n+1):=⟨r%(n+1),Nat.mod_lt _ (by omega)⟩
  unfold Pair
  simp only [R_fin_index]
  change (s (i+t)=a∧s (i+1+t)=b)↔(s (i+t)=a∧s (i+t+1)=b)
  rw [show i+1+t=i+t+1 by abel]

theorem triple_rotate {n:Nat} (s:State n) (r:Nat) (i:Fin (n+1)) (a b c:Fin 4):
    Triple ((R n^r) s) i a b c↔Triple s (i+⟨r%(n+1),Nat.mod_lt _ (by omega)⟩) a b c:=by
  let t:Fin (n+1):=⟨r%(n+1),Nat.mod_lt _ (by omega)⟩
  unfold Triple
  simp only [R_fin_index]
  change (s (i+t)=a∧s (i+1+t)=b∧s (i+2+t)=c)↔(s (i+t)=a∧s (i+t+1)=b∧s (i+t+2)=c)
  rw [show i+1+t=i+t+1 by abel,show i+2+t=i+t+2 by abel]

theorem spine_core_incompatible {n v:Nat} (hn:8≤n) (g:Fin 3) (H:spineRange n g v) (b:Fin 7):
    ¬(R n).SameCycle (spineD n g v) (prefixD n (coreCode b)):=by
  intro E
  obtain ⟨r,hr⟩:=E.exists_nat_pow_eq
  have C:=counts_rotate (spineD n g v) r
  rw [hr,spine_counts hn g H,code_counts hn _ (coreCode_short b)] at C
  obtain ⟨G,B⟩:=core_matching g b C
  subst g b
  have P:Pair (prefixD n (coreCode 2)) 0 2 2:=by
    unfold Pair prefixD
    simp [coreCode,Nat.mod_eq_of_lt (show 1<n+1 by omega)]
  rw [←hr,pair_rotate] at P
  exact noB22 hn H _ P

theorem spine_boundary_incompatible {n v:Nat} (hn:8≤n) (g:Fin 3) (H:spineRange n g v) (b:Fin 17):
    ¬(R n).SameCycle (spineD n g v) (prefixD n (bCode b)):=by
  intro E
  obtain ⟨r,hr⟩:=E.exists_nat_pow_eq
  have C:=counts_rotate (spineD n g v) r
  rw [hr,spine_counts hn g H,code_counts hn _ (bCode_short b)] at C
  rcases boundary_matching g b C with ⟨G,B⟩|⟨G,B⟩|⟨G,B⟩
  · subst g b
    have P:Triple (prefixD n (bCode 6)) 0 1 1 1:=by
      unfold Triple prefixD
      simp [bCode,Nat.mod_eq_of_lt (show 1<n+1 by omega),Nat.mod_eq_of_lt (show 2<n+1 by omega)]
    rw [←hr,triple_rotate] at P
    exact noAAA hn H _ P
  · subst g
    rcases B with B|B
    · subst b
      have P:Pair (prefixD n (bCode 4)) (⟨2,by omega⟩:Fin (n+1)) 3 2:=by
        unfold Pair prefixD
        simp [bCode,Fin.val_add,Nat.mod_eq_of_lt (show 1<n+1 by omega),Nat.mod_eq_of_lt (show 2+1<n+1 by omega)]
      rw [←hr,pair_rotate] at P
      exact noB32 hn H _ P
    · subst b
      have P:Pair (prefixD n (bCode 9)) (⟨3,by omega⟩:Fin (n+1)) 3 2:=by
        unfold Pair prefixD
        simp [bCode,Fin.val_add,Nat.mod_eq_of_lt (show 1<n+1 by omega),Nat.mod_eq_of_lt (show 3+1<n+1 by omega)]
      rw [←hr,pair_rotate] at P
      exact noB32 hn H _ P
  · subst g
    rcases B with B|B
    · subst b
      have P:Pair (prefixD n (bCode 3)) (⟨1,by omega⟩:Fin (n+1)) 1 2:=by
        unfold Pair prefixD
        simp [bCode,Fin.val_add,Nat.mod_eq_of_lt (show 1<n+1 by omega),Nat.mod_eq_of_lt (show 1+1<n+1 by omega)]
      rw [←hr,pair_rotate] at P
      exact noC12 hn H _ P
    · subst b
      have P:Pair (prefixD n (bCode 15)) (⟨2,by omega⟩:Fin (n+1)) 1 2:=by
        unfold Pair prefixD
        simp [bCode,Fin.val_add,Nat.mod_eq_of_lt (show 1<n+1 by omega),Nat.mod_eq_of_lt (show 2+1<n+1 by omega)]
      rw [←hr,pair_rotate] at P
      exact noC12 hn H _ P

theorem spine_noncore {n:Nat} (hn:8≤n) {s:State n} {c:Fin 4} (H:SpineWant s c):
    s∉QuaternarySevenCore.core n := by
  intro hs
  obtain ⟨b,hb⟩:=core_short hn hs
  obtain ⟨g,v,r,hv,E,hc⟩:=H
  have T:(R n).SameCycle (spineD n g v) (delta s):=by rw [E];exact SameCycle.rfl.pow_right
  exact spine_core_incompatible hn g hv b (T.trans hb)

theorem spine_boundary_disjoint {n:Nat} (hn:8≤n) {s t:State n} {a b:Fin 4}
    (A:SpineWant s a) (B:BoundaryWant t b) (E:(F n).SameCycle s t):False:=by
  obtain ⟨g,v,r,hv,F,ha⟩:=spine_want_rotate (by omega) A E
  obtain ⟨i,H,hc⟩:=B
  have T:(R n).SameCycle (spineD n g v) (delta t):=by rw [F];exact SameCycle.rfl.pow_right
  exact spine_boundary_incompatible hn g hv i (T.trans H)
end QuaternaryCross
#print axioms QuaternaryCross.spine_noncore
#print axioms QuaternaryCross.spine_boundary_disjoint
