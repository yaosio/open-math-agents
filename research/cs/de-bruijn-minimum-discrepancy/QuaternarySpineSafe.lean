import QuaternaryPatternUnique
namespace QuaternarySpineSafe
open Equiv Equiv.Perm QuaternaryRegister QuaternaryGreedy QuaternaryExtension QuaternaryDelta QuaternaryEditReach QuaternarySupport QuaternarySparse QuaternaryProper QuaternaryForced QuaternaryMarker QuaternaryMarkerUnique QuaternaryColorAssign QuaternaryPattern QuaternaryPatternLocal QuaternaryPatternUnique
set_option maxHeartbeats 0

theorem spine_no_marker {n v r:Nat} (hn:8≤n) (g:Fin 3) (H:spineRange n g v)
    {s:State n} (E:delta s=(R n^r) (spineD n g v)) (j:Fin (n+1)):¬Mark s j:=by
  intro hs
  have K:=marker_pair (by omega) hs
  let k:Fin (n+1):=⟨r%(n+1),Nat.mod_lt _ (by omega)⟩
  rw [E] at K
  simp only [R_fin_index] at K
  change (spineD n g v (j+k)=2∧spineD n g v (j+1+k)=2)∨
    (spineD n g v (j+k)=2∧spineD n g v (j+1+k)=1)∨
    (spineD n g v (j+k)=3∧spineD n g v (j+1+k)=2)∨
    (spineD n g v (j+k)=3∧spineD n g v (j+1+k)=1) at K
  rw [show j+1+k=j+k+1 by abel] at K
  fin_cases g
  · have V:=spineA_values (v:=v) (j+k)
    rcases K with ⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩ <;> change spineD n 0 v (j+k)=_ at A <;> rw [A] at V <;> simp at V
  · exact B_no_pair hn H (j+k) K
  · obtain ⟨L,M,N⟩:=C_pair_context hn H (j+k)
    rcases K with ⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
    · have C:=marker22_after hn hs
      have J1:delta s j=2:=by rw [E,R_fin_index];exact A
      have J2:delta s (j+1)=2:=by rw [E,R_fin_index];change spineD n 2 v (j+1+k)=2;rw [show j+1+k=j+k+1 by abel];exact B
      apply C J1 J2
      rw [E,R_fin_index]
      change spineD n 2 v (j+2+k)=1
      rw [show j+2+k=j+k+2 by abel]
      exact L ⟨A,B⟩
    · have C:=marker21_before hn hs
      have J1:delta s j=2:=by rw [E,R_fin_index];exact A
      have J2:delta s (j+1)=1:=by rw [E,R_fin_index];change spineD n 2 v (j+1+k)=1;rw [show j+1+k=j+k+1 by abel];exact B
      apply C J1 J2
      rw [E,R_fin_index]
      change spineD n 2 v (j-1+k)=2
      rw [show j-1+k=j+k-1 by abel]
      exact M ⟨A,B⟩
    · exact N A
    · exact N A

def SpineWant {n:Nat} (s:State n) (c:Fin 4):Prop :=
  ∃ (g:Fin 3)(v r:Nat), spineRange n g v∧delta s=(R n^r) (spineD n g v)∧c=spineColor g v

theorem spine_want_rotate {n:Nat} (hn:0<n) {s t:State n} {c:Fin 4}
    (H:SpineWant s c) (E:(F n).SameCycle s t):SpineWant t c:=by
  obtain ⟨g,v,r,h,V,hc⟩:=H
  obtain ⟨k,hk⟩:=E.exists_nat_pow_eq
  refine ⟨g,v,k+r,h,?_,hc⟩
  rw [←hk,delta_rotate hn,V,←mul_apply,←pow_add]

theorem spine_want_no_marker {n:Nat} (hn:8≤n) {s t:State n} {c:Fin 4}
    (H:SpineWant s c) (E:(F n).SameCycle s t) (j:Fin (n+1)):¬Mark t j:=by
  obtain ⟨g,v,r,Hr,Hd,Hc⟩:=spine_want_rotate (by omega) H E
  exact spine_no_marker hn g Hr Hd j

-- No need to invert a rotation explicitly: all markers, profiles and
-- local predicates are rotation invariant. For binary comparison,
-- the same argument applies directly to the rotated D word.
theorem spine_want_no_binary {n:Nat} (hn:8≤n) {s t:State n} {c:Fin 4}
    (H:SpineWant s c) (E:(F n).SameCycle s t):¬BinaryRep t:=by
  intro ht
  obtain ⟨g,v,r,Hr,Hd,Hc⟩:=spine_want_rotate (by omega) H E
  by_cases G:g=0
  · subst g
    have H2:profile (delta t) 2=0:=by rw [Hd,profile_rotate,spineA_profile2]
    have H3:profile (delta t) 3=0:=by rw [Hd,profile_rotate,spine_notB_profile3 (by decide)]
    rcases binary_delta0 ht with A|A
    · have J:=profile_nonzero_of_exists ⟨0,A⟩;omega
    · have J:=profile_nonzero_of_exists ⟨0,A⟩;omega
  · have H2:=spine_two_twos G Hr
    rw [←profile_rotate (spineD n g v) r 2,←Hd] at H2
    have J:=binary_profile2_le ht
    omega

theorem spine_want_unique {n:Nat} (hn:8≤n) {s t:State n} {a b:Fin 4}
    (A:SpineWant s a) (B:SpineWant t b) (E:(F n).SameCycle s t):a=b:=by
  obtain ⟨g,v,r,H,V,Ha⟩:=spine_want_rotate (by omega) A E
  obtain ⟨h,w,k,J,W,Hb⟩:=B
  have Z:(R n^r) (spineD n g v)=(R n^k) (spineD n h w):=V.symm.trans W
  -- Recover equality of necklaces via the unique anchor, without huge
  -- natural power subtraction.
  have HG:g=h:=by
    -- compare the profiles directly
    have P2:=profile_rotate (spineD n g v) r 2
    have Q2:=profile_rotate (spineD n h w) k 2
    have P3:=profile_rotate (spineD n g v) r 3
    have Q3:=profile_rotate (spineD n h w) k 3
    rw [Z,Q2] at P2
    rw [Z,Q3] at P3
    by_contra N
    by_cases G:g=0
    · subst g;rw [spineA_profile2] at P2
      have K:=spine_two_twos (Ne.symm N) J;omega
    · by_cases H0:h=0
      · subst h;rw [spineA_profile2] at P2
        have K:=spine_two_twos G H;omega
      · by_cases G1:g=1
        · subst g;rw [spine_notB_profile3 (Ne.symm N)] at P3
          have K:=spineB_profile3 H;omega
        · by_cases H1:h=1
          · subst h;rw [spine_notB_profile3 G1] at P3
            have K:=spineB_profile3 J;omega
          · fin_cases g <;> fin_cases h <;> simp_all
  subst h
  let kr:Fin (n+1):=⟨r%(n+1),Nat.mod_lt _ (by omega)⟩
  let kk:Fin (n+1):=⟨k%(n+1),Nat.mod_lt _ (by omega)⟩
  have H0:anchor g ((R n^r) (spineD n g v)) (-kr):=by
    rw [anchor_rotate]
    change anchor g (spineD n g v) (-kr+kr)
    rw [neg_add_cancel]
    exact (anchor_unique hn g H 0).2 rfl
  rw [Z,anchor_rotate] at H0
  change anchor g (spineD n g w) (-kr+kk) at H0
  have F:= (anchor_unique hn g J _).1 H0
  have G:kk=kr:=by
    calc kk=kr+(-kr+kk):=by abel
         _=kr:=by rw [F,add_zero]
  have Vw:spineD n g v=spineD n g w:=by
    funext i
    have A:=congrFun Z (i-kr)
    rw [R_fin_index,R_fin_index] at A
    change spineD n g v (i-kr+kr)=spineD n g w (i-kr+kk) at A
    rw [G,sub_add_cancel] at A
    exact A
  rw [Ha,Hb,spine_equal_v hn g H J Vw]

end QuaternarySpineSafe
#print axioms QuaternarySpineSafe.spine_want_unique
#print axioms QuaternarySpineSafe.spine_want_no_marker
