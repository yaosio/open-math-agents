import QuaternaryPatternLocal
namespace QuaternaryPatternUnique
open Equiv Equiv.Perm QuaternaryRegister QuaternaryGreedy QuaternaryExtension QuaternaryDelta QuaternaryEditReach QuaternarySupport QuaternarySparse QuaternaryProper QuaternaryForced QuaternaryMarker QuaternaryMarkerUnique QuaternaryColorAssign QuaternaryPattern QuaternaryPatternLocal
set_option maxHeartbeats 0

theorem spineA_profile2 {n v:Nat} : profile (spineD n 0 v) 2=0:=by
  apply profile_of_all
  intro i
  rcases spineA_values (v:=v) i with E|E <;> rw [E] <;> decide

theorem spineB_profile3 {n v:Nat} (H:spineRange n 1 v):0<profile (spineD n 1 v) 3:=by
  have hv:=H.1
  have hV:v≤n-3:=by simpa [spineRange] using H.2
  apply profile_nonzero_of_exists
  refine ⟨⟨v+1,by omega⟩,?_⟩
  simp [spineD,show v+1≠0 by omega,show v+1≠v by omega]

theorem spine_notB_profile3 {n v:Nat} {g:Fin 3} (hg:g≠1):profile (spineD n g v) 3=0:=by
  apply profile_of_all
  intro i
  unfold spineD
  split_ifs <;> decide

theorem spine_kind_same {n v w r:Nat} {g h:Fin 3} (H:spineRange n g v) (J:spineRange n h w)
    (E:(R n^r) (spineD n g v)=spineD n h w):g=h:=by
  have P2:=profile_rotate (spineD n g v) r 2
  have P3:=profile_rotate (spineD n g v) r 3
  rw [E] at P2 P3
  by_contra Hne
  by_cases G:g=0
  · subst g
    rw [spineA_profile2] at P2
    have K:=spine_two_twos (Ne.symm Hne) J
    omega
  · by_cases H0:h=0
    · subst h
      rw [spineA_profile2] at P2
      have K:=spine_two_twos G H
      omega
    · by_cases G1:g=1
      · subst g
        rw [spine_notB_profile3 (Ne.symm Hne)] at P3
        have K:=spineB_profile3 H
        omega
      · by_cases H1:h=1
        · subst h
          rw [spine_notB_profile3 G1] at P3
          have K:=spineB_profile3 J
          omega
        · fin_cases g <;> fin_cases h <;> simp_all

def anchor {n:Nat} (g:Fin 3) (s:State n) (i:Fin (n+1)):Prop :=
  if g=0 then s i=1∧s (i+1)=1 else s i=2∧s (i-1)=0∧s (i+1)=0

theorem A_val1 {n v:Nat} (i:Fin (n+1)):
    spineD n 0 v i=1↔i.val=0∨i.val=1∨i.val=v := by
  simp [spineD]
  tauto

theorem anchor_unique {n v:Nat} (hn:8≤n) (g:Fin 3) (H:spineRange n g v) (i:Fin (n+1)):
    anchor g (spineD n g v) i↔i=0 := by
  have hv:=H.1
  have hi:=i.isLt
  fin_cases g
  · have hV:v≤n-1:=by simpa [spineRange] using H.2
    change (spineD n 0 v i=1∧spineD n 0 v (i+1)=1)↔i=0
    rw [A_val1,A_val1,val1 hn]
    constructor
    · rintro ⟨A,B⟩
      apply Fin.ext
      change i.val=0
      rw [if_neg (by rcases A with A|A|A <;> omega)] at B
      rcases A with A|A|A <;> rcases B with B|B|B <;> omega
    · intro J;subst i
      simp [show (0:Nat)≠n by omega]
  · have hV:v≤n-3:=by simpa [spineRange] using H.2
    change (spineD n 1 v i=2∧spineD n 1 v (i-1)=0∧spineD n 1 v (i+1)=0)↔i=0
    constructor
    · rintro ⟨A,B,C⟩
      rw [B_val2 hv] at A
      rcases A with A|A
      · exact Fin.ext A
      · have J:spineD n 1 v (i+1)=3:=(B_val3 hv _).2 (by rw [val1 hn,if_neg (by omega),A])
        rw [C] at J;contradiction
    · intro J;subst i
      simp [spineD,val1 hn,valm hn,show (0:Nat)≠n by omega,show n≠v by omega,show n≠v+1 by omega,show 1≠v by omega,show 1≠v+1 by omega,show v≠0 by omega,show n≠0 by omega,Nat.mod_eq_of_lt (show 1<n+1 by omega)]
  · have hV:v≤n-3:=by simpa [spineRange] using H.2
    change (spineD n 2 v i=2∧spineD n 2 v (i-1)=0∧spineD n 2 v (i+1)=0)↔i=0
    constructor
    · rintro ⟨A,B,C⟩
      rw [C_val2 hv] at A
      rcases A with A|A|A
      · exact Fin.ext A
      · have J:spineD n 2 v (i+1)=2:=(C_val2 hv _).2 (by rw [val1 hn,if_neg (by omega),A];exact Or.inr (Or.inr rfl))
        rw [C] at J;contradiction
      · have J:spineD n 2 v (i-1)=2:=(C_val2 hv _).2 (by rw [valm hn,if_neg (by omega)];exact Or.inr (Or.inl (by omega)))
        rw [B] at J;contradiction
    · intro J;subst i
      simp [spineD,val1 hn,valm hn,show (0:Nat)≠n by omega,show n≠v by omega,show n≠v+1 by omega,show n≠v+2 by omega,show 1≠v by omega,show 1≠v+1 by omega,show 1≠v+2 by omega,show v≠0 by omega,show n≠0 by omega,Nat.mod_eq_of_lt (show 1<n+1 by omega)]

theorem anchor_rotate {n:Nat} (g:Fin 3) (s:State n) (r:Nat) (i:Fin (n+1)):
    anchor g ((R n^r) s) i↔anchor g s (i+⟨r%(n+1),Nat.mod_lt _ (by omega)⟩) := by
  unfold anchor
  simp only [R_fin_index]
  let k:Fin (n+1):=⟨r%(n+1),Nat.mod_lt _ (by omega)⟩
  change (if g=0 then s (i+k)=1∧s (i+1+k)=1 else s (i+k)=2∧s (i-1+k)=0∧s (i+1+k)=0) ↔
    (if g=0 then s (i+k)=1∧s (i+k+1)=1 else s (i+k)=2∧s (i+k-1)=0∧s (i+k+1)=0)
  rw [show i+1+k=i+k+1 by abel,show i-1+k=i+k-1 by abel]

theorem spine_equal_v {n v w:Nat} (hn:8≤n) (g:Fin 3) (H:spineRange n g v) (J:spineRange n g w)
    (E:spineD n g v=spineD n g w):v=w:=by
  have hv:=H.1
  have hw:=J.1
  have hvN:v<n+1:=by have K:=H.2;split_ifs at K <;> omega
  have hwN:w<n+1:=by have K:=J.2;split_ifs at K <;> omega
  have A:=congrFun E (⟨v,hvN⟩:Fin (n+1))
  have B:=congrFun E (⟨w,hwN⟩:Fin (n+1))
  fin_cases g
  all_goals simp [spineD,show v≠0 by omega,show w≠0 by omega,show v≠1 by omega,show w≠1 by omega] at A B
  all_goals (try split_ifs at A B) <;> first | omega | contradiction

theorem spine_injective {n v w r:Nat} (hn:8≤n) {g h:Fin 3}
    (H:spineRange n g v) (J:spineRange n h w)
    (E:(R n^r) (spineD n g v)=spineD n h w):g=h∧v=w:=by
  have HG:=spine_kind_same H J E
  subst h
  have K:anchor g (spineD n g w) 0:=(anchor_unique hn g J 0).2 rfl
  rw [←E,anchor_rotate] at K
  have T:((0:Fin (n+1))+⟨r%(n+1),Nat.mod_lt _ (by omega)⟩)=0:=(anchor_unique hn g H _).1 K
  simp only [zero_add] at T
  have E':(R n^r) (spineD n g v)=spineD n g v:=by
    funext i
    rw [R_fin_index,T,add_zero]
  rw [E'] at E
  exact ⟨rfl,spine_equal_v hn g H J E⟩

end QuaternaryPatternUnique
#print axioms QuaternaryPatternUnique.spine_injective
