import QuaternaryBoundarySeed
import QuaternaryCoreExceptions
namespace QuaternaryBoundaryClass
open Equiv Equiv.Perm QuaternaryRegister QuaternaryForced QuaternaryMarker QuaternaryMarkerUnique QuaternaryColorAssign QuaternaryCoreClassify QuaternaryCoreExceptions QuaternaryCodes QuaternaryBoundarySeed QuaternaryBoundaryEdges
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem idxLeft {n a b c:Nat} (h:a≤n):b+(n-a+c)-n=b+c-a:=by omega
theorem idxWrap {n a b:Nat} (h:a+1≤n):n-a+n-(n+1)+b-n=b-(a+1):=by omega
theorem idxWrap0 {n b:Nat} (h:1≤n):n+n-(n+1)+b-n=b-1:=by omega


def phase (n:Nat) (b:Fin 17) (r:Nat) (q:Fin 4):State n:=
 translateQ ((F n^r) (bWord n b)) q

def Facts {n:Nat} (b:Fin 17) (s:State n):Prop:=
 (BinaryRep s→bColor b=3)∧(∀ j,Mark s j→bColor b=markColor s j)

theorem zero_cut_impossible {n:Nat} (hn:8≤n) (b:Fin 17) (q:Fin 4)
    (H:Admissible (phase n b 0 q)):False:=by
  have E:bWord n b (Fin.last n)=1:=by fin_cases b <;> simp [bWord,bSeed,tailD,idx,Nat.mod_eq_of_lt]; all_goals (try omega)
  have K:=H.1
  change translateQ ((F n^0) (bWord n b)) q (Fin.last n)=0 at K
  simp [translateQ,E] at K
  have Q:q=3:=by fin_cases q <;> simp_all
  have Z:bWord n b 0=0:=by unfold bWord tailD;have I:=bseed_len b;rw [if_pos (by change 0+(bSeed b).length<n+1;omega)]
  apply H.2.1 0
  simp [phase,translateQ,Z,Q]


theorem c_0_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 0 (n-1) q)):
    Facts 0 (phase n 0 (n-1) q) := by
  have L:phase n 0 (n-1) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 0)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 0) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+2<n+1 then 0 else ([2, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+2-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  constructor
  · intro _
    decide
  · intro j M
    have V:=M.2.2.1
    unfold phase at V
    rw [shift_at (bWord n 0) (n-1) (by omega)] at V
    unfold bWord tailD at V
    simp only [bSeed,Fin.val_mk,List.length_cons,List.length_nil,Nat.reduceAdd] at V
    have hj:=j.isLt

    all_goals by_cases h0:j.val=0 <;> (try omega)

    all_goals by_cases h1:j.val=1 <;> (try omega)

    all_goals by_cases h2:j.val=2 <;> (try omega)

    all_goals by_cases h3:j.val=3 <;> (try omega)

    all_goals by_cases h4:j.val=4 <;> (try omega)

    all_goals by_cases hN0:j.val=n-0 <;> (try omega)

    all_goals by_cases hN1:j.val=n-1 <;> (try omega)

    all_goals by_cases hN2:j.val=n-2 <;> (try omega)

    all_goals by_cases hN3:j.val=n-3 <;> (try omega)

    all_goals by_cases hN4:j.val=n-4 <;> (try omega)

    all_goals simp [h0,h1,h2,h3,h4,hN0,hN1,hN2,hN3,hN4] at V
    all_goals (try split_ifs at V) <;> (try omega) <;> (try simp (disch := omega) only [idxLeft,idxWrap,idxWrap0,Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub] at V) <;> (try omega) <;> contradiction

theorem c_0_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 0 (n) q)):
    Facts 0 (phase n 0 (n) q) := by
  have L:phase n 0 (n) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 0)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 0) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+2<n+1 then 0 else ([2, 1]:List (Fin 4)).getD (n+(n)-(n+1)+2-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+2-(n+1)=0 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 0 (n) 1 (⟨0,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 0) (n) (by omega) 1 (⟨0,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 0+(n)<n+1;omega)]
    change (if 0+(n)+2<n+1 then 0 else ([2, 1]:List (Fin 4)).getD (0+(n)+2-(n+1)) 0) +1 = _
    rw [if_neg (by omega),show 0+(n)+2-(n+1)=1 by omega]
    rfl
  have F:phase n 0 (n) 1 (⟨1,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 0) (n) (by omega) 1 (⟨1,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬1+(n)<n+1;omega)]
    change (if 1+(n)-(n+1)+2<n+1 then 0 else ([2, 1]:List (Fin 4)).getD (1+(n)-(n+1)+2-(n+1)) 0) +1 +1 = _
    rw [if_pos (by omega)]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 0=1 at KK
  omega

theorem c_1_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 1 (n-3) q)):
    Facts 1 (phase n 1 (n-3) q) := by
  have L:phase n 1 (n-3) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-3)) (bWord n 1)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 1) (n-3) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-3)<n+1;omega)]
    change (if n+(n-3)-(n+1)+4<n+1 then 0 else ([1, 3, 0, 1]:List (Fin 4)).getD (n+(n-3)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨2,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 1) (n-3) (by omega) 3 (⟨2,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 2+(n-3)<n+1;omega)]
  change (if 2+(n-3)+4<n+1 then 0 else ([1, 3, 0, 1]:List (Fin 4)).getD (2+(n-3)+4-(n+1)) 0) +3 = _
  rw [if_neg (by omega),show 2+(n-3)+4-(n+1)=2 by omega]
  rfl

theorem c_1_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 1 (n-2) q)):
    Facts 1 (phase n 1 (n-2) q) := by
  have L:phase n 1 (n-2) q (Fin.last n) = 2+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 1)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 1) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+4<n+1 then 0 else ([1, 3, 0, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-2)-(n+1)+4-(n+1)=0 by omega]
    rfl
  have Q:q=2:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨2,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 1) (n-2) (by omega) 2 (⟨2,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 2+(n-2)<n+1;omega)]
  change (if 2+(n-2)+4<n+1 then 0 else ([1, 3, 0, 1]:List (Fin 4)).getD (2+(n-2)+4-(n+1)) 0) +2 = _
  rw [if_neg (by omega),show 2+(n-2)+4-(n+1)=3 by omega]
  rfl

theorem c_1_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 1 (n-1) q)):
    Facts 1 (phase n 1 (n-1) q) := by
  have L:phase n 1 (n-1) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 1)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 1) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+4<n+1 then 0 else ([1, 3, 0, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+4-(n+1)=1 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  have E:phase n 1 (n-1) 0 (⟨n-1,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 1) (n-1) (by omega) 0 (⟨n-1,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n-1+(n-1)<n+1;omega)]
    change (if n-1+(n-1)-(n+1)+4<n+1 then 0 else ([1, 3, 0, 1]:List (Fin 4)).getD (n-1+(n-1)-(n+1)+4-(n+1)) 0) +1 +0 = _
    rw [if_neg (by omega),show n-1+(n-1)-(n+1)+4-(n+1)=0 by omega]
    rfl
  constructor
  · intro B
    have V:=B.1 (⟨n-1,by omega⟩:Fin (n+1))
    rw [E] at V
    contradiction
  · intro j M
    have J:=marker_unique_pos M E

    rw [←J]
    have P:phase n 1 (n-1) 0 (⟨n-2,by omega⟩:Fin (n+1))=1:=by
      unfold phase
      rw [shift_at (bWord n 1) (n-1) (by omega) 0 (⟨n-2,by omega⟩:Fin (n+1))]
      rw [dif_neg (by change ¬n-2+(n-1)<n+1;omega)]
      change (if n-2+(n-1)-(n+1)+4<n+1 then 0 else ([1, 3, 0, 1]:List (Fin 4)).getD (n-2+(n-1)-(n+1)+4-(n+1)) 0) +1 +0 = _
      rw [if_pos (by omega)]
      rfl
    have B:before (⟨n-1,by omega⟩:Fin (n+1))=(⟨n-2,by omega⟩:Fin (n+1)):=by apply Fin.ext;simp [before] <;> omega
    unfold markColor

    have Z:phase n 1 (n-1) 0 0=0:=by
      unfold phase
      change translateQ ((F n^(n-1)) (bWord n 1)) 0 (⟨0,by omega⟩:Fin (n+1))=0
      rw [shift_at (bWord n 1) (n-1) (by omega) 0 (⟨0,by omega⟩:Fin (n+1))]
      rw [dif_pos (by change 0+(n-1)<n+1;omega)]
      change (if 0+(n-1)+4<n+1 then 0 else ([1, 3, 0, 1]:List (Fin 4)).getD (0+(n-1)+4-(n+1)) 0) +0 = _
      rw [if_neg (by omega),show 0+(n-1)+4-(n+1)=2 by omega]
      rfl
    have ND:¬dense (phase n 1 (n-1) 0):=by
      intro D
      have V:=D 0
      rw [Z] at V
      simp [show 0≠n by omega,show 0≠n-1 by omega] at V
    rw [if_neg ND,B,P]
    decide

theorem c_1_3 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 1 (n) q)):
    Facts 1 (phase n 1 (n) q) := by
  have L:phase n 1 (n) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 1)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 1) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+4<n+1 then 0 else ([1, 3, 0, 1]:List (Fin 4)).getD (n+(n)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+4-(n+1)=2 by omega]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨n-1,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 1) (n) (by omega) 3 (⟨n-1,by omega⟩:Fin (n+1))]
  rw [dif_neg (by change ¬n-1+(n)<n+1;omega)]
  change (if n-1+(n)-(n+1)+4<n+1 then 0 else ([1, 3, 0, 1]:List (Fin 4)).getD (n-1+(n)-(n+1)+4-(n+1)) 0) +1 +3 = _
  rw [if_neg (by omega),show n-1+(n)-(n+1)+4-(n+1)=1 by omega]
  rfl

theorem c_2_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 2 (n-4) q)):
    Facts 2 (phase n 2 (n-4) q) := by
  have L:phase n 2 (n-4) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-4)) (bWord n 2)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 2) (n-4) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-4)<n+1;omega)]
    change (if n+(n-4)-(n+1)+5<n+1 then 0 else ([2, 1, 3, 0, 1]:List (Fin 4)).getD (n+(n-4)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨3,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 2) (n-4) (by omega) 3 (⟨3,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 3+(n-4)<n+1;omega)]
  change (if 3+(n-4)+5<n+1 then 0 else ([2, 1, 3, 0, 1]:List (Fin 4)).getD (3+(n-4)+5-(n+1)) 0) +3 = _
  rw [if_neg (by omega),show 3+(n-4)+5-(n+1)=3 by omega]
  rfl

theorem c_2_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 2 (n-3) q)):
    Facts 2 (phase n 2 (n-3) q) := by
  have L:phase n 2 (n-3) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n-3)) (bWord n 2)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 2) (n-3) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-3)<n+1;omega)]
    change (if n+(n-3)-(n+1)+5<n+1 then 0 else ([2, 1, 3, 0, 1]:List (Fin 4)).getD (n+(n-3)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-3)-(n+1)+5-(n+1)=0 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 2 (n-3) 1 (⟨0,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 2) (n-3) (by omega) 1 (⟨0,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 0+(n-3)<n+1;omega)]
    change (if 0+(n-3)+5<n+1 then 0 else ([2, 1, 3, 0, 1]:List (Fin 4)).getD (0+(n-3)+5-(n+1)) 0) +1 = _
    rw [if_neg (by omega),show 0+(n-3)+5-(n+1)=1 by omega]
    rfl
  have F:phase n 2 (n-3) 1 (⟨3,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 2) (n-3) (by omega) 1 (⟨3,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 3+(n-3)<n+1;omega)]
    change (if 3+(n-3)+5<n+1 then 0 else ([2, 1, 3, 0, 1]:List (Fin 4)).getD (3+(n-3)+5-(n+1)) 0) +1 = _
    rw [if_neg (by omega),show 3+(n-3)+5-(n+1)=4 by omega]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 0=3 at KK
  omega

theorem c_2_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 2 (n-2) q)):
    Facts 2 (phase n 2 (n-2) q) := by
  have L:phase n 2 (n-2) q (Fin.last n) = 2+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 2)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 2) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+5<n+1 then 0 else ([2, 1, 3, 0, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-2)-(n+1)+5-(n+1)=1 by omega]
    rfl
  have Q:q=2:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨2,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 2) (n-2) (by omega) 2 (⟨2,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 2+(n-2)<n+1;omega)]
  change (if 2+(n-2)+5<n+1 then 0 else ([2, 1, 3, 0, 1]:List (Fin 4)).getD (2+(n-2)+5-(n+1)) 0) +2 = _
  rw [if_neg (by omega),show 2+(n-2)+5-(n+1)=4 by omega]
  rfl

theorem c_2_3 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 2 (n-1) q)):
    Facts 2 (phase n 2 (n-1) q) := by
  have L:phase n 2 (n-1) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 2)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 2) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+5<n+1 then 0 else ([2, 1, 3, 0, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+5-(n+1)=2 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨n-2,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 2) (n-1) (by omega) 0 (⟨n-2,by omega⟩:Fin (n+1))]
  rw [dif_neg (by change ¬n-2+(n-1)<n+1;omega)]
  change (if n-2+(n-1)-(n+1)+5<n+1 then 0 else ([2, 1, 3, 0, 1]:List (Fin 4)).getD (n-2+(n-1)-(n+1)+5-(n+1)) 0) +1 +0 = _
  rw [if_neg (by omega),show n-2+(n-1)-(n+1)+5-(n+1)=0 by omega]
  rfl

theorem c_2_4 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 2 (n) q)):
    Facts 2 (phase n 2 (n) q) := by
  have L:phase n 2 (n) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 2)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 2) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+5<n+1 then 0 else ([2, 1, 3, 0, 1]:List (Fin 4)).getD (n+(n)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+5-(n+1)=3 by omega]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨n-1,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 2) (n) (by omega) 3 (⟨n-1,by omega⟩:Fin (n+1))]
  rw [dif_neg (by change ¬n-1+(n)<n+1;omega)]
  change (if n-1+(n)-(n+1)+5<n+1 then 0 else ([2, 1, 3, 0, 1]:List (Fin 4)).getD (n-1+(n)-(n+1)+5-(n+1)) 0) +1 +3 = _
  rw [if_neg (by omega),show n-1+(n)-(n+1)+5-(n+1)=2 by omega]
  rfl

theorem c_3_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 3 (n-3) q)):
    Facts 3 (phase n 3 (n-3) q) := by
  have L:phase n 3 (n-3) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-3)) (bWord n 3)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 3) (n-3) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-3)<n+1;omega)]
    change (if n+(n-3)-(n+1)+4<n+1 then 0 else ([2, 1, 3, 1]:List (Fin 4)).getD (n+(n-3)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  have E:phase n 3 (n-3) 3 (⟨2,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 3) (n-3) (by omega) 3 (⟨2,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 2+(n-3)<n+1;omega)]
    change (if 2+(n-3)+4<n+1 then 0 else ([2, 1, 3, 1]:List (Fin 4)).getD (2+(n-3)+4-(n+1)) 0) +3 = _
    rw [if_neg (by omega),show 2+(n-3)+4-(n+1)=2 by omega]
    rfl
  constructor
  · intro B
    have V:=B.1 (⟨2,by omega⟩:Fin (n+1))
    rw [E] at V
    contradiction
  · intro j M
    have J:=marker_unique_pos M E

    rw [←J]
    have P:phase n 3 (n-3) 3 (⟨1,by omega⟩:Fin (n+1))=0:=by
      unfold phase
      rw [shift_at (bWord n 3) (n-3) (by omega) 3 (⟨1,by omega⟩:Fin (n+1))]
      rw [dif_pos (by change 1+(n-3)<n+1;omega)]
      change (if 1+(n-3)+4<n+1 then 0 else ([2, 1, 3, 1]:List (Fin 4)).getD (1+(n-3)+4-(n+1)) 0) +3 = _
      rw [if_neg (by omega),show 1+(n-3)+4-(n+1)=1 by omega]
      rfl
    have B:before (⟨2,by omega⟩:Fin (n+1))=(⟨1,by omega⟩:Fin (n+1)):=by apply Fin.ext;simp [before] <;> omega
    unfold markColor

    split
    · decide
    · rw [B,P];decide

theorem c_3_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 3 (n-2) q)):
    Facts 3 (phase n 3 (n-2) q) := by
  have L:phase n 3 (n-2) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 3)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 3) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+4<n+1 then 0 else ([2, 1, 3, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-2)-(n+1)+4-(n+1)=0 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 3 (n-2) 1 (⟨0,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 3) (n-2) (by omega) 1 (⟨0,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 0+(n-2)<n+1;omega)]
    change (if 0+(n-2)+4<n+1 then 0 else ([2, 1, 3, 1]:List (Fin 4)).getD (0+(n-2)+4-(n+1)) 0) +1 = _
    rw [if_neg (by omega),show 0+(n-2)+4-(n+1)=1 by omega]
    rfl
  have F:phase n 3 (n-2) 1 (⟨2,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 3) (n-2) (by omega) 1 (⟨2,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 2+(n-2)<n+1;omega)]
    change (if 2+(n-2)+4<n+1 then 0 else ([2, 1, 3, 1]:List (Fin 4)).getD (2+(n-2)+4-(n+1)) 0) +1 = _
    rw [if_neg (by omega),show 2+(n-2)+4-(n+1)=3 by omega]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 0=2 at KK
  omega

theorem c_3_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 3 (n-1) q)):
    Facts 3 (phase n 3 (n-1) q) := by
  have L:phase n 3 (n-1) q (Fin.last n) = 2+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 3)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 3) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+4<n+1 then 0 else ([2, 1, 3, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+4-(n+1)=1 by omega]
    rfl
  have Q:q=2:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨1,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 3) (n-1) (by omega) 2 (⟨1,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 1+(n-1)<n+1;omega)]
  change (if 1+(n-1)+4<n+1 then 0 else ([2, 1, 3, 1]:List (Fin 4)).getD (1+(n-1)+4-(n+1)) 0) +2 = _
  rw [if_neg (by omega),show 1+(n-1)+4-(n+1)=3 by omega]
  rfl

theorem c_3_3 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 3 (n) q)):
    Facts 3 (phase n 3 (n) q) := by
  have L:phase n 3 (n) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 3)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 3) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+4<n+1 then 0 else ([2, 1, 3, 1]:List (Fin 4)).getD (n+(n)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+4-(n+1)=2 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨n-2,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 3) (n) (by omega) 0 (⟨n-2,by omega⟩:Fin (n+1))]
  rw [dif_neg (by change ¬n-2+(n)<n+1;omega)]
  change (if n-2+(n)-(n+1)+4<n+1 then 0 else ([2, 1, 3, 1]:List (Fin 4)).getD (n-2+(n)-(n+1)+4-(n+1)) 0) +1 +0 = _
  rw [if_neg (by omega),show n-2+(n)-(n+1)+4-(n+1)=0 by omega]
  rfl

theorem c_4_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 4 (n-3) q)):
    Facts 4 (phase n 4 (n-3) q) := by
  have L:phase n 4 (n-3) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-3)) (bWord n 4)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 4) (n-3) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-3)<n+1;omega)]
    change (if n+(n-3)-(n+1)+4<n+1 then 0 else ([2, 2, 3, 1]:List (Fin 4)).getD (n+(n-3)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  have E:phase n 4 (n-3) 3 (⟨2,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 4) (n-3) (by omega) 3 (⟨2,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 2+(n-3)<n+1;omega)]
    change (if 2+(n-3)+4<n+1 then 0 else ([2, 2, 3, 1]:List (Fin 4)).getD (2+(n-3)+4-(n+1)) 0) +3 = _
    rw [if_neg (by omega),show 2+(n-3)+4-(n+1)=2 by omega]
    rfl
  constructor
  · intro B
    have V:=B.1 (⟨2,by omega⟩:Fin (n+1))
    rw [E] at V
    contradiction
  · intro j M
    have J:=marker_unique_pos M E

    rw [←J]
    have P:phase n 4 (n-3) 3 (⟨1,by omega⟩:Fin (n+1))=1:=by
      unfold phase
      rw [shift_at (bWord n 4) (n-3) (by omega) 3 (⟨1,by omega⟩:Fin (n+1))]
      rw [dif_pos (by change 1+(n-3)<n+1;omega)]
      change (if 1+(n-3)+4<n+1 then 0 else ([2, 2, 3, 1]:List (Fin 4)).getD (1+(n-3)+4-(n+1)) 0) +3 = _
      rw [if_neg (by omega),show 1+(n-3)+4-(n+1)=1 by omega]
      rfl
    have B:before (⟨2,by omega⟩:Fin (n+1))=(⟨1,by omega⟩:Fin (n+1)):=by apply Fin.ext;simp [before] <;> omega
    unfold markColor

    have ND:¬dense (phase n 4 (n-3) 3):=by
      intro D
      have V:=D (⟨2,by omega⟩:Fin (n+1))
      rw [E] at V
      simp [show 2≠n by omega,show 2≠n-1 by omega] at V
    rw [if_neg ND,B,P]
    decide

theorem c_4_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 4 (n-2) q)):
    Facts 4 (phase n 4 (n-2) q) := by
  have L:phase n 4 (n-2) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 4)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 4) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+4<n+1 then 0 else ([2, 2, 3, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-2)-(n+1)+4-(n+1)=0 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨0,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 4) (n-2) (by omega) 1 (⟨0,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 0+(n-2)<n+1;omega)]
  change (if 0+(n-2)+4<n+1 then 0 else ([2, 2, 3, 1]:List (Fin 4)).getD (0+(n-2)+4-(n+1)) 0) +1 = _
  rw [if_neg (by omega),show 0+(n-2)+4-(n+1)=1 by omega]
  rfl

theorem c_4_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 4 (n-1) q)):
    Facts 4 (phase n 4 (n-1) q) := by
  have L:phase n 4 (n-1) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 4)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 4) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+4<n+1 then 0 else ([2, 2, 3, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+4-(n+1)=1 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 4 (n-1) 1 (⟨1,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 4) (n-1) (by omega) 1 (⟨1,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 1+(n-1)<n+1;omega)]
    change (if 1+(n-1)+4<n+1 then 0 else ([2, 2, 3, 1]:List (Fin 4)).getD (1+(n-1)+4-(n+1)) 0) +1 = _
    rw [if_neg (by omega),show 1+(n-1)+4-(n+1)=3 by omega]
    rfl
  have F:phase n 4 (n-1) 1 (⟨2,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 4) (n-1) (by omega) 1 (⟨2,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬2+(n-1)<n+1;omega)]
    change (if 2+(n-1)-(n+1)+4<n+1 then 0 else ([2, 2, 3, 1]:List (Fin 4)).getD (2+(n-1)-(n+1)+4-(n+1)) 0) +1 +1 = _
    rw [if_pos (by omega)]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 1=2 at KK
  omega

theorem c_4_3 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 4 (n) q)):
    Facts 4 (phase n 4 (n) q) := by
  have L:phase n 4 (n) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 4)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 4) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+4<n+1 then 0 else ([2, 2, 3, 1]:List (Fin 4)).getD (n+(n)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+4-(n+1)=2 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨n-2,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 4) (n) (by omega) 0 (⟨n-2,by omega⟩:Fin (n+1))]
  rw [dif_neg (by change ¬n-2+(n)<n+1;omega)]
  change (if n-2+(n)-(n+1)+4<n+1 then 0 else ([2, 2, 3, 1]:List (Fin 4)).getD (n-2+(n)-(n+1)+4-(n+1)) 0) +1 +0 = _
  rw [if_neg (by omega),show n-2+(n)-(n+1)+4-(n+1)=0 by omega]
  rfl

theorem c_5_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 5 (n-2) q)):
    Facts 5 (phase n 5 (n-2) q) := by
  have L:phase n 5 (n-2) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 5)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 5) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+3<n+1 then 0 else ([2, 2, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+3-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  constructor
  · intro _
    decide
  · intro j M
    have V:=M.2.2.1
    unfold phase at V
    rw [shift_at (bWord n 5) (n-2) (by omega)] at V
    unfold bWord tailD at V
    simp only [bSeed,Fin.val_mk,List.length_cons,List.length_nil,Nat.reduceAdd] at V
    have hj:=j.isLt

    all_goals by_cases h0:j.val=0 <;> (try omega)

    all_goals by_cases h1:j.val=1 <;> (try omega)

    all_goals by_cases h2:j.val=2 <;> (try omega)

    all_goals by_cases h3:j.val=3 <;> (try omega)

    all_goals by_cases h4:j.val=4 <;> (try omega)

    all_goals by_cases hN0:j.val=n-0 <;> (try omega)

    all_goals by_cases hN1:j.val=n-1 <;> (try omega)

    all_goals by_cases hN2:j.val=n-2 <;> (try omega)

    all_goals by_cases hN3:j.val=n-3 <;> (try omega)

    all_goals by_cases hN4:j.val=n-4 <;> (try omega)

    all_goals simp [h0,h1,h2,h3,h4,hN0,hN1,hN2,hN3,hN4] at V
    all_goals (try split_ifs at V) <;> (try omega) <;> (try simp (disch := omega) only [idxLeft,idxWrap,idxWrap0,Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub] at V) <;> (try omega) <;> contradiction

theorem c_5_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 5 (n-1) q)):
    Facts 5 (phase n 5 (n-1) q) := by
  have L:phase n 5 (n-1) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 5)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 5) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+3<n+1 then 0 else ([2, 2, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+3-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+3-(n+1)=0 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨0,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 5) (n-1) (by omega) 1 (⟨0,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 0+(n-1)<n+1;omega)]
  change (if 0+(n-1)+3<n+1 then 0 else ([2, 2, 1]:List (Fin 4)).getD (0+(n-1)+3-(n+1)) 0) +1 = _
  rw [if_neg (by omega),show 0+(n-1)+3-(n+1)=1 by omega]
  rfl

theorem c_5_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 5 (n) q)):
    Facts 5 (phase n 5 (n) q) := by
  have L:phase n 5 (n) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 5)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 5) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+3<n+1 then 0 else ([2, 2, 1]:List (Fin 4)).getD (n+(n)-(n+1)+3-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+3-(n+1)=1 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 5 (n) 1 (⟨0,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 5) (n) (by omega) 1 (⟨0,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 0+(n)<n+1;omega)]
    change (if 0+(n)+3<n+1 then 0 else ([2, 2, 1]:List (Fin 4)).getD (0+(n)+3-(n+1)) 0) +1 = _
    rw [if_neg (by omega),show 0+(n)+3-(n+1)=2 by omega]
    rfl
  have F:phase n 5 (n) 1 (⟨1,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 5) (n) (by omega) 1 (⟨1,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬1+(n)<n+1;omega)]
    change (if 1+(n)-(n+1)+3<n+1 then 0 else ([2, 2, 1]:List (Fin 4)).getD (1+(n)-(n+1)+3-(n+1)) 0) +1 +1 = _
    rw [if_pos (by omega)]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 0=1 at KK
  omega

theorem c_6_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 6 (n-2) q)):
    Facts 6 (phase n 6 (n-2) q) := by
  have L:phase n 6 (n-2) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 6)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 6) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+3<n+1 then 0 else ([3, 2, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+3-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  have E:phase n 6 (n-2) 3 (⟨0,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 6) (n-2) (by omega) 3 (⟨0,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 0+(n-2)<n+1;omega)]
    change (if 0+(n-2)+3<n+1 then 0 else ([3, 2, 1]:List (Fin 4)).getD (0+(n-2)+3-(n+1)) 0) +3 = _
    rw [if_neg (by omega),show 0+(n-2)+3-(n+1)=0 by omega]
    rfl
  constructor
  · intro B
    have V:=B.1 (⟨0,by omega⟩:Fin (n+1))
    rw [E] at V
    contradiction
  · intro j M
    have J:=marker_unique_pos M E

    exact False.elim (M.1 J.symm)

theorem c_6_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 6 (n-1) q)):
    Facts 6 (phase n 6 (n-1) q) := by
  have L:phase n 6 (n-1) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 6)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 6) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+3<n+1 then 0 else ([3, 2, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+3-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+3-(n+1)=0 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  have E:phase n 6 (n-1) 0 (⟨0,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 6) (n-1) (by omega) 0 (⟨0,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 0+(n-1)<n+1;omega)]
    change (if 0+(n-1)+3<n+1 then 0 else ([3, 2, 1]:List (Fin 4)).getD (0+(n-1)+3-(n+1)) 0) +0 = _
    rw [if_neg (by omega),show 0+(n-1)+3-(n+1)=1 by omega]
    rfl
  constructor
  · intro B
    have V:=B.1 (⟨0,by omega⟩:Fin (n+1))
    rw [E] at V
    contradiction
  · intro j M
    have J:=marker_unique_pos M E

    exact False.elim (M.1 J.symm)

theorem c_6_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 6 (n) q)):
    Facts 6 (phase n 6 (n) q) := by
  have L:phase n 6 (n) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 6)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 6) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+3<n+1 then 0 else ([3, 2, 1]:List (Fin 4)).getD (n+(n)-(n+1)+3-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+3-(n+1)=1 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 6 (n) 1 (⟨0,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 6) (n) (by omega) 1 (⟨0,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 0+(n)<n+1;omega)]
    change (if 0+(n)+3<n+1 then 0 else ([3, 2, 1]:List (Fin 4)).getD (0+(n)+3-(n+1)) 0) +1 = _
    rw [if_neg (by omega),show 0+(n)+3-(n+1)=2 by omega]
    rfl
  have F:phase n 6 (n) 1 (⟨1,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 6) (n) (by omega) 1 (⟨1,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬1+(n)<n+1;omega)]
    change (if 1+(n)-(n+1)+3<n+1 then 0 else ([3, 2, 1]:List (Fin 4)).getD (1+(n)-(n+1)+3-(n+1)) 0) +1 +1 = _
    rw [if_pos (by omega)]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 0=1 at KK
  omega

theorem c_7_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 7 (n-3) q)):
    Facts 7 (phase n 7 (n-3) q) := by
  have L:phase n 7 (n-3) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-3)) (bWord n 7)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 7) (n-3) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-3)<n+1;omega)]
    change (if n+(n-3)-(n+1)+4<n+1 then 0 else ([3, 2, 3, 1]:List (Fin 4)).getD (n+(n-3)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 7 (n-3) 3 (⟨0,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 7) (n-3) (by omega) 3 (⟨0,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 0+(n-3)<n+1;omega)]
    change (if 0+(n-3)+4<n+1 then 0 else ([3, 2, 3, 1]:List (Fin 4)).getD (0+(n-3)+4-(n+1)) 0) +3 = _
    rw [if_neg (by omega),show 0+(n-3)+4-(n+1)=0 by omega]
    rfl
  have F:phase n 7 (n-3) 3 (⟨2,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 7) (n-3) (by omega) 3 (⟨2,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 2+(n-3)<n+1;omega)]
    change (if 2+(n-3)+4<n+1 then 0 else ([3, 2, 3, 1]:List (Fin 4)).getD (2+(n-3)+4-(n+1)) 0) +3 = _
    rw [if_neg (by omega),show 2+(n-3)+4-(n+1)=2 by omega]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 0=2 at KK
  omega

theorem c_7_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 7 (n-2) q)):
    Facts 7 (phase n 7 (n-2) q) := by
  have L:phase n 7 (n-2) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 7)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 7) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+4<n+1 then 0 else ([3, 2, 3, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-2)-(n+1)+4-(n+1)=0 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨1,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 7) (n-2) (by omega) 0 (⟨1,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 1+(n-2)<n+1;omega)]
  change (if 1+(n-2)+4<n+1 then 0 else ([3, 2, 3, 1]:List (Fin 4)).getD (1+(n-2)+4-(n+1)) 0) +0 = _
  rw [if_neg (by omega),show 1+(n-2)+4-(n+1)=2 by omega]
  rfl

theorem c_7_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 7 (n-1) q)):
    Facts 7 (phase n 7 (n-1) q) := by
  have L:phase n 7 (n-1) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 7)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 7) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+4<n+1 then 0 else ([3, 2, 3, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+4-(n+1)=1 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 7 (n-1) 1 (⟨1,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 7) (n-1) (by omega) 1 (⟨1,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 1+(n-1)<n+1;omega)]
    change (if 1+(n-1)+4<n+1 then 0 else ([3, 2, 3, 1]:List (Fin 4)).getD (1+(n-1)+4-(n+1)) 0) +1 = _
    rw [if_neg (by omega),show 1+(n-1)+4-(n+1)=3 by omega]
    rfl
  have F:phase n 7 (n-1) 1 (⟨2,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 7) (n-1) (by omega) 1 (⟨2,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬2+(n-1)<n+1;omega)]
    change (if 2+(n-1)-(n+1)+4<n+1 then 0 else ([3, 2, 3, 1]:List (Fin 4)).getD (2+(n-1)-(n+1)+4-(n+1)) 0) +1 +1 = _
    rw [if_pos (by omega)]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 1=2 at KK
  omega

theorem c_7_3 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 7 (n) q)):
    Facts 7 (phase n 7 (n) q) := by
  have L:phase n 7 (n) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 7)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 7) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+4<n+1 then 0 else ([3, 2, 3, 1]:List (Fin 4)).getD (n+(n)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+4-(n+1)=2 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨n-1,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 7) (n) (by omega) 0 (⟨n-1,by omega⟩:Fin (n+1))]
  rw [dif_neg (by change ¬n-1+(n)<n+1;omega)]
  change (if n-1+(n)-(n+1)+4<n+1 then 0 else ([3, 2, 3, 1]:List (Fin 4)).getD (n-1+(n)-(n+1)+4-(n+1)) 0) +1 +0 = _
  rw [if_neg (by omega),show n-1+(n)-(n+1)+4-(n+1)=1 by omega]
  rfl

theorem c_8_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 8 (n-4) q)):
    Facts 8 (phase n 8 (n-4) q) := by
  have L:phase n 8 (n-4) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-4)) (bWord n 8)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 8) (n-4) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-4)<n+1;omega)]
    change (if n+(n-4)-(n+1)+5<n+1 then 0 else ([2, 3, 2, 3, 1]:List (Fin 4)).getD (n+(n-4)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 8 (n-4) 3 (⟨1,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 8) (n-4) (by omega) 3 (⟨1,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 1+(n-4)<n+1;omega)]
    change (if 1+(n-4)+5<n+1 then 0 else ([2, 3, 2, 3, 1]:List (Fin 4)).getD (1+(n-4)+5-(n+1)) 0) +3 = _
    rw [if_neg (by omega),show 1+(n-4)+5-(n+1)=1 by omega]
    rfl
  have F:phase n 8 (n-4) 3 (⟨3,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 8) (n-4) (by omega) 3 (⟨3,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 3+(n-4)<n+1;omega)]
    change (if 3+(n-4)+5<n+1 then 0 else ([2, 3, 2, 3, 1]:List (Fin 4)).getD (3+(n-4)+5-(n+1)) 0) +3 = _
    rw [if_neg (by omega),show 3+(n-4)+5-(n+1)=3 by omega]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 1=3 at KK
  omega

theorem c_8_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 8 (n-3) q)):
    Facts 8 (phase n 8 (n-3) q) := by
  have L:phase n 8 (n-3) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n-3)) (bWord n 8)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 8) (n-3) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-3)<n+1;omega)]
    change (if n+(n-3)-(n+1)+5<n+1 then 0 else ([2, 3, 2, 3, 1]:List (Fin 4)).getD (n+(n-3)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-3)-(n+1)+5-(n+1)=0 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨1,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 8) (n-3) (by omega) 1 (⟨1,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 1+(n-3)<n+1;omega)]
  change (if 1+(n-3)+5<n+1 then 0 else ([2, 3, 2, 3, 1]:List (Fin 4)).getD (1+(n-3)+5-(n+1)) 0) +1 = _
  rw [if_neg (by omega),show 1+(n-3)+5-(n+1)=2 by omega]
  rfl

theorem c_8_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 8 (n-2) q)):
    Facts 8 (phase n 8 (n-2) q) := by
  have L:phase n 8 (n-2) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 8)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 8) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+5<n+1 then 0 else ([2, 3, 2, 3, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-2)-(n+1)+5-(n+1)=1 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨1,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 8) (n-2) (by omega) 0 (⟨1,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 1+(n-2)<n+1;omega)]
  change (if 1+(n-2)+5<n+1 then 0 else ([2, 3, 2, 3, 1]:List (Fin 4)).getD (1+(n-2)+5-(n+1)) 0) +0 = _
  rw [if_neg (by omega),show 1+(n-2)+5-(n+1)=3 by omega]
  rfl

theorem c_8_3 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 8 (n-1) q)):
    Facts 8 (phase n 8 (n-1) q) := by
  have L:phase n 8 (n-1) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 8)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 8) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+5<n+1 then 0 else ([2, 3, 2, 3, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+5-(n+1)=2 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 8 (n-1) 1 (⟨1,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 8) (n-1) (by omega) 1 (⟨1,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 1+(n-1)<n+1;omega)]
    change (if 1+(n-1)+5<n+1 then 0 else ([2, 3, 2, 3, 1]:List (Fin 4)).getD (1+(n-1)+5-(n+1)) 0) +1 = _
    rw [if_neg (by omega),show 1+(n-1)+5-(n+1)=4 by omega]
    rfl
  have F:phase n 8 (n-1) 1 (⟨2,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 8) (n-1) (by omega) 1 (⟨2,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬2+(n-1)<n+1;omega)]
    change (if 2+(n-1)-(n+1)+5<n+1 then 0 else ([2, 3, 2, 3, 1]:List (Fin 4)).getD (2+(n-1)-(n+1)+5-(n+1)) 0) +1 +1 = _
    rw [if_pos (by omega)]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 1=2 at KK
  omega

theorem c_8_4 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 8 (n) q)):
    Facts 8 (phase n 8 (n) q) := by
  have L:phase n 8 (n) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 8)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 8) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+5<n+1 then 0 else ([2, 3, 2, 3, 1]:List (Fin 4)).getD (n+(n)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+5-(n+1)=3 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨n-3,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 8) (n) (by omega) 0 (⟨n-3,by omega⟩:Fin (n+1))]
  rw [dif_neg (by change ¬n-3+(n)<n+1;omega)]
  change (if n-3+(n)-(n+1)+5<n+1 then 0 else ([2, 3, 2, 3, 1]:List (Fin 4)).getD (n-3+(n)-(n+1)+5-(n+1)) 0) +1 +0 = _
  rw [if_neg (by omega),show n-3+(n)-(n+1)+5-(n+1)=0 by omega]
  rfl

theorem c_9_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 9 (n-4) q)):
    Facts 9 (phase n 9 (n-4) q) := by
  have L:phase n 9 (n-4) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-4)) (bWord n 9)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 9) (n-4) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-4)<n+1;omega)]
    change (if n+(n-4)-(n+1)+5<n+1 then 0 else ([2, 2, 2, 3, 1]:List (Fin 4)).getD (n+(n-4)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  have E:phase n 9 (n-4) 3 (⟨3,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 9) (n-4) (by omega) 3 (⟨3,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 3+(n-4)<n+1;omega)]
    change (if 3+(n-4)+5<n+1 then 0 else ([2, 2, 2, 3, 1]:List (Fin 4)).getD (3+(n-4)+5-(n+1)) 0) +3 = _
    rw [if_neg (by omega),show 3+(n-4)+5-(n+1)=3 by omega]
    rfl
  constructor
  · intro B
    have V:=B.1 (⟨3,by omega⟩:Fin (n+1))
    rw [E] at V
    contradiction
  · intro j M
    have J:=marker_unique_pos M E

    rw [←J]
    have P:phase n 9 (n-4) 3 (⟨2,by omega⟩:Fin (n+1))=1:=by
      unfold phase
      rw [shift_at (bWord n 9) (n-4) (by omega) 3 (⟨2,by omega⟩:Fin (n+1))]
      rw [dif_pos (by change 2+(n-4)<n+1;omega)]
      change (if 2+(n-4)+5<n+1 then 0 else ([2, 2, 2, 3, 1]:List (Fin 4)).getD (2+(n-4)+5-(n+1)) 0) +3 = _
      rw [if_neg (by omega),show 2+(n-4)+5-(n+1)=2 by omega]
      rfl
    have B:before (⟨3,by omega⟩:Fin (n+1))=(⟨2,by omega⟩:Fin (n+1)):=by apply Fin.ext;simp [before] <;> omega
    unfold markColor

    have ND:¬dense (phase n 9 (n-4) 3):=by
      intro D
      have V:=D (⟨3,by omega⟩:Fin (n+1))
      rw [E] at V
      simp [show 3≠n by omega,show 3≠n-1 by omega] at V
    rw [if_neg ND,B,P]
    decide

theorem c_9_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 9 (n-3) q)):
    Facts 9 (phase n 9 (n-3) q) := by
  have L:phase n 9 (n-3) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n-3)) (bWord n 9)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 9) (n-3) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-3)<n+1;omega)]
    change (if n+(n-3)-(n+1)+5<n+1 then 0 else ([2, 2, 2, 3, 1]:List (Fin 4)).getD (n+(n-3)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-3)-(n+1)+5-(n+1)=0 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨0,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 9) (n-3) (by omega) 1 (⟨0,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 0+(n-3)<n+1;omega)]
  change (if 0+(n-3)+5<n+1 then 0 else ([2, 2, 2, 3, 1]:List (Fin 4)).getD (0+(n-3)+5-(n+1)) 0) +1 = _
  rw [if_neg (by omega),show 0+(n-3)+5-(n+1)=1 by omega]
  rfl

theorem c_9_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 9 (n-2) q)):
    Facts 9 (phase n 9 (n-2) q) := by
  have L:phase n 9 (n-2) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 9)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 9) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+5<n+1 then 0 else ([2, 2, 2, 3, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-2)-(n+1)+5-(n+1)=1 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨0,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 9) (n-2) (by omega) 1 (⟨0,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 0+(n-2)<n+1;omega)]
  change (if 0+(n-2)+5<n+1 then 0 else ([2, 2, 2, 3, 1]:List (Fin 4)).getD (0+(n-2)+5-(n+1)) 0) +1 = _
  rw [if_neg (by omega),show 0+(n-2)+5-(n+1)=2 by omega]
  rfl

theorem c_9_3 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 9 (n-1) q)):
    Facts 9 (phase n 9 (n-1) q) := by
  have L:phase n 9 (n-1) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 9)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 9) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+5<n+1 then 0 else ([2, 2, 2, 3, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+5-(n+1)=2 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 9 (n-1) 1 (⟨1,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 9) (n-1) (by omega) 1 (⟨1,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 1+(n-1)<n+1;omega)]
    change (if 1+(n-1)+5<n+1 then 0 else ([2, 2, 2, 3, 1]:List (Fin 4)).getD (1+(n-1)+5-(n+1)) 0) +1 = _
    rw [if_neg (by omega),show 1+(n-1)+5-(n+1)=4 by omega]
    rfl
  have F:phase n 9 (n-1) 1 (⟨2,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 9) (n-1) (by omega) 1 (⟨2,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬2+(n-1)<n+1;omega)]
    change (if 2+(n-1)-(n+1)+5<n+1 then 0 else ([2, 2, 2, 3, 1]:List (Fin 4)).getD (2+(n-1)-(n+1)+5-(n+1)) 0) +1 +1 = _
    rw [if_pos (by omega)]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 1=2 at KK
  omega

theorem c_9_4 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 9 (n) q)):
    Facts 9 (phase n 9 (n) q) := by
  have L:phase n 9 (n) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 9)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 9) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+5<n+1 then 0 else ([2, 2, 2, 3, 1]:List (Fin 4)).getD (n+(n)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+5-(n+1)=3 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨n-3,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 9) (n) (by omega) 0 (⟨n-3,by omega⟩:Fin (n+1))]
  rw [dif_neg (by change ¬n-3+(n)<n+1;omega)]
  change (if n-3+(n)-(n+1)+5<n+1 then 0 else ([2, 2, 2, 3, 1]:List (Fin 4)).getD (n-3+(n)-(n+1)+5-(n+1)) 0) +1 +0 = _
  rw [if_neg (by omega),show n-3+(n)-(n+1)+5-(n+1)=0 by omega]
  rfl

theorem c_10_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 10 (n-3) q)):
    Facts 10 (phase n 10 (n-3) q) := by
  have L:phase n 10 (n-3) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-3)) (bWord n 10)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 10) (n-3) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-3)<n+1;omega)]
    change (if n+(n-3)-(n+1)+4<n+1 then 0 else ([2, 2, 2, 1]:List (Fin 4)).getD (n+(n-3)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  constructor
  · intro _
    decide
  · intro j M
    have V:=M.2.2.1
    unfold phase at V
    rw [shift_at (bWord n 10) (n-3) (by omega)] at V
    unfold bWord tailD at V
    simp only [bSeed,Fin.val_mk,List.length_cons,List.length_nil,Nat.reduceAdd] at V
    have hj:=j.isLt

    all_goals by_cases h0:j.val=0 <;> (try omega)

    all_goals by_cases h1:j.val=1 <;> (try omega)

    all_goals by_cases h2:j.val=2 <;> (try omega)

    all_goals by_cases h3:j.val=3 <;> (try omega)

    all_goals by_cases h4:j.val=4 <;> (try omega)

    all_goals by_cases hN0:j.val=n-0 <;> (try omega)

    all_goals by_cases hN1:j.val=n-1 <;> (try omega)

    all_goals by_cases hN2:j.val=n-2 <;> (try omega)

    all_goals by_cases hN3:j.val=n-3 <;> (try omega)

    all_goals by_cases hN4:j.val=n-4 <;> (try omega)

    all_goals simp [h0,h1,h2,h3,h4,hN0,hN1,hN2,hN3,hN4] at V
    all_goals (try split_ifs at V) <;> (try omega) <;> (try simp (disch := omega) only [idxLeft,idxWrap,idxWrap0,Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub] at V) <;> (try omega) <;> contradiction

theorem c_10_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 10 (n-2) q)):
    Facts 10 (phase n 10 (n-2) q) := by
  have L:phase n 10 (n-2) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 10)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 10) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+4<n+1 then 0 else ([2, 2, 2, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-2)-(n+1)+4-(n+1)=0 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨0,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 10) (n-2) (by omega) 1 (⟨0,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 0+(n-2)<n+1;omega)]
  change (if 0+(n-2)+4<n+1 then 0 else ([2, 2, 2, 1]:List (Fin 4)).getD (0+(n-2)+4-(n+1)) 0) +1 = _
  rw [if_neg (by omega),show 0+(n-2)+4-(n+1)=1 by omega]
  rfl

theorem c_10_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 10 (n-1) q)):
    Facts 10 (phase n 10 (n-1) q) := by
  have L:phase n 10 (n-1) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 10)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 10) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+4<n+1 then 0 else ([2, 2, 2, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+4-(n+1)=1 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨0,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 10) (n-1) (by omega) 1 (⟨0,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 0+(n-1)<n+1;omega)]
  change (if 0+(n-1)+4<n+1 then 0 else ([2, 2, 2, 1]:List (Fin 4)).getD (0+(n-1)+4-(n+1)) 0) +1 = _
  rw [if_neg (by omega),show 0+(n-1)+4-(n+1)=2 by omega]
  rfl

theorem c_10_3 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 10 (n) q)):
    Facts 10 (phase n 10 (n) q) := by
  have L:phase n 10 (n) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 10)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 10) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+4<n+1 then 0 else ([2, 2, 2, 1]:List (Fin 4)).getD (n+(n)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+4-(n+1)=2 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 10 (n) 1 (⟨0,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 10) (n) (by omega) 1 (⟨0,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 0+(n)<n+1;omega)]
    change (if 0+(n)+4<n+1 then 0 else ([2, 2, 2, 1]:List (Fin 4)).getD (0+(n)+4-(n+1)) 0) +1 = _
    rw [if_neg (by omega),show 0+(n)+4-(n+1)=3 by omega]
    rfl
  have F:phase n 10 (n) 1 (⟨1,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 10) (n) (by omega) 1 (⟨1,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬1+(n)<n+1;omega)]
    change (if 1+(n)-(n+1)+4<n+1 then 0 else ([2, 2, 2, 1]:List (Fin 4)).getD (1+(n)-(n+1)+4-(n+1)) 0) +1 +1 = _
    rw [if_pos (by omega)]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 0=1 at KK
  omega

theorem c_11_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 11 (n-2) q)):
    Facts 11 (phase n 11 (n-2) q) := by
  have L:phase n 11 (n-2) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 11)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 11) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+3<n+1 then 0 else ([3, 3, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+3-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 11 (n-2) 3 (⟨0,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 11) (n-2) (by omega) 3 (⟨0,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 0+(n-2)<n+1;omega)]
    change (if 0+(n-2)+3<n+1 then 0 else ([3, 3, 1]:List (Fin 4)).getD (0+(n-2)+3-(n+1)) 0) +3 = _
    rw [if_neg (by omega),show 0+(n-2)+3-(n+1)=0 by omega]
    rfl
  have F:phase n 11 (n-2) 3 (⟨1,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 11) (n-2) (by omega) 3 (⟨1,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 1+(n-2)<n+1;omega)]
    change (if 1+(n-2)+3<n+1 then 0 else ([3, 3, 1]:List (Fin 4)).getD (1+(n-2)+3-(n+1)) 0) +3 = _
    rw [if_neg (by omega),show 1+(n-2)+3-(n+1)=1 by omega]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 0=1 at KK
  omega

theorem c_11_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 11 (n-1) q)):
    Facts 11 (phase n 11 (n-1) q) := by
  have L:phase n 11 (n-1) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 11)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 11) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+3<n+1 then 0 else ([3, 3, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+3-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+3-(n+1)=0 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨0,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 11) (n-1) (by omega) 0 (⟨0,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 0+(n-1)<n+1;omega)]
  change (if 0+(n-1)+3<n+1 then 0 else ([3, 3, 1]:List (Fin 4)).getD (0+(n-1)+3-(n+1)) 0) +0 = _
  rw [if_neg (by omega),show 0+(n-1)+3-(n+1)=1 by omega]
  rfl

theorem c_11_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 11 (n) q)):
    Facts 11 (phase n 11 (n) q) := by
  have L:phase n 11 (n) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 11)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 11) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+3<n+1 then 0 else ([3, 3, 1]:List (Fin 4)).getD (n+(n)-(n+1)+3-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+3-(n+1)=1 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  constructor
  · intro _
    decide
  · intro j M
    have V:=M.2.2.1
    unfold phase at V
    rw [shift_at (bWord n 11) (n) (by omega)] at V
    unfold bWord tailD at V
    simp only [bSeed,Fin.val_mk,List.length_cons,List.length_nil,Nat.reduceAdd] at V
    have hj:=j.isLt

    all_goals by_cases h0:j.val=0 <;> (try omega)

    all_goals by_cases h1:j.val=1 <;> (try omega)

    all_goals by_cases h2:j.val=2 <;> (try omega)

    all_goals by_cases h3:j.val=3 <;> (try omega)

    all_goals by_cases h4:j.val=4 <;> (try omega)

    all_goals by_cases hN0:j.val=n-0 <;> (try omega)

    all_goals by_cases hN1:j.val=n-1 <;> (try omega)

    all_goals by_cases hN2:j.val=n-2 <;> (try omega)

    all_goals by_cases hN3:j.val=n-3 <;> (try omega)

    all_goals by_cases hN4:j.val=n-4 <;> (try omega)

    all_goals simp [h0,h1,h2,h3,h4,hN0,hN1,hN2,hN3,hN4] at V
    all_goals (try split_ifs at V) <;> (try omega) <;> (try simp (disch := omega) only [idxLeft,idxWrap,idxWrap0,Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub] at V) <;> (try omega) <;> contradiction

theorem c_12_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 12 (n-4) q)):
    Facts 12 (phase n 12 (n-4) q) := by
  have L:phase n 12 (n-4) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-4)) (bWord n 12)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 12) (n-4) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-4)<n+1;omega)]
    change (if n+(n-4)-(n+1)+5<n+1 then 0 else ([1, 0, 0, 3, 1]:List (Fin 4)).getD (n+(n-4)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨1,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 12) (n-4) (by omega) 3 (⟨1,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 1+(n-4)<n+1;omega)]
  change (if 1+(n-4)+5<n+1 then 0 else ([1, 0, 0, 3, 1]:List (Fin 4)).getD (1+(n-4)+5-(n+1)) 0) +3 = _
  rw [if_neg (by omega),show 1+(n-4)+5-(n+1)=1 by omega]
  rfl

theorem c_12_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 12 (n-3) q)):
    Facts 12 (phase n 12 (n-3) q) := by
  have L:phase n 12 (n-3) q (Fin.last n) = 2+q := by
    unfold phase
    change translateQ ((F n^(n-3)) (bWord n 12)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 12) (n-3) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-3)<n+1;omega)]
    change (if n+(n-3)-(n+1)+5<n+1 then 0 else ([1, 0, 0, 3, 1]:List (Fin 4)).getD (n+(n-3)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-3)-(n+1)+5-(n+1)=0 by omega]
    rfl
  have Q:q=2:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨3,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 12) (n-3) (by omega) 2 (⟨3,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 3+(n-3)<n+1;omega)]
  change (if 3+(n-3)+5<n+1 then 0 else ([1, 0, 0, 3, 1]:List (Fin 4)).getD (3+(n-3)+5-(n+1)) 0) +2 = _
  rw [if_neg (by omega),show 3+(n-3)+5-(n+1)=4 by omega]
  rfl

theorem c_12_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 12 (n-2) q)):
    Facts 12 (phase n 12 (n-2) q) := by
  have L:phase n 12 (n-2) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 12)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 12) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+5<n+1 then 0 else ([1, 0, 0, 3, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-2)-(n+1)+5-(n+1)=1 by omega]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨0,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 12) (n-2) (by omega) 3 (⟨0,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 0+(n-2)<n+1;omega)]
  change (if 0+(n-2)+5<n+1 then 0 else ([1, 0, 0, 3, 1]:List (Fin 4)).getD (0+(n-2)+5-(n+1)) 0) +3 = _
  rw [if_neg (by omega),show 0+(n-2)+5-(n+1)=2 by omega]
  rfl

theorem c_12_3 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 12 (n-1) q)):
    Facts 12 (phase n 12 (n-1) q) := by
  have L:phase n 12 (n-1) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 12)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 12) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+5<n+1 then 0 else ([1, 0, 0, 3, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+5-(n+1)=2 by omega]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  have E:phase n 12 (n-1) 3 (⟨0,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 12) (n-1) (by omega) 3 (⟨0,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 0+(n-1)<n+1;omega)]
    change (if 0+(n-1)+5<n+1 then 0 else ([1, 0, 0, 3, 1]:List (Fin 4)).getD (0+(n-1)+5-(n+1)) 0) +3 = _
    rw [if_neg (by omega),show 0+(n-1)+5-(n+1)=3 by omega]
    rfl
  constructor
  · intro B
    have V:=B.1 (⟨0,by omega⟩:Fin (n+1))
    rw [E] at V
    contradiction
  · intro j M
    have J:=marker_unique_pos M E

    exact False.elim (M.1 J.symm)

theorem c_12_4 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 12 (n) q)):
    Facts 12 (phase n 12 (n) q) := by
  have L:phase n 12 (n) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 12)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 12) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+5<n+1 then 0 else ([1, 0, 0, 3, 1]:List (Fin 4)).getD (n+(n)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+5-(n+1)=3 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  have E:phase n 12 (n) 0 (⟨n-3,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 12) (n) (by omega) 0 (⟨n-3,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n-3+(n)<n+1;omega)]
    change (if n-3+(n)-(n+1)+5<n+1 then 0 else ([1, 0, 0, 3, 1]:List (Fin 4)).getD (n-3+(n)-(n+1)+5-(n+1)) 0) +1 +0 = _
    rw [if_neg (by omega),show n-3+(n)-(n+1)+5-(n+1)=0 by omega]
    rfl
  constructor
  · intro B
    have V:=B.1 (⟨n-3,by omega⟩:Fin (n+1))
    rw [E] at V
    contradiction
  · intro j M
    have J:=marker_unique_pos M E

    rw [←J]
    have P:phase n 12 (n) 0 (⟨n-4,by omega⟩:Fin (n+1))=1:=by
      unfold phase
      rw [shift_at (bWord n 12) (n) (by omega) 0 (⟨n-4,by omega⟩:Fin (n+1))]
      rw [dif_neg (by change ¬n-4+(n)<n+1;omega)]
      change (if n-4+(n)-(n+1)+5<n+1 then 0 else ([1, 0, 0, 3, 1]:List (Fin 4)).getD (n-4+(n)-(n+1)+5-(n+1)) 0) +1 +0 = _
      rw [if_pos (by omega)]
      rfl
    have B:before (⟨n-3,by omega⟩:Fin (n+1))=(⟨n-4,by omega⟩:Fin (n+1)):=by apply Fin.ext;simp [before] <;> omega
    unfold markColor

    have ND:¬dense (phase n 12 (n) 0):=by
      intro D
      have V:=D (⟨n-3,by omega⟩:Fin (n+1))
      rw [E] at V
      simp [show n-3≠n by omega,show n-3≠n-1 by omega] at V
    rw [if_neg ND,B,P]
    decide

theorem c_13_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 13 (n-4) q)):
    Facts 13 (phase n 13 (n-4) q) := by
  have L:phase n 13 (n-4) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-4)) (bWord n 13)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 13) (n-4) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-4)<n+1;omega)]
    change (if n+(n-4)-(n+1)+5<n+1 then 0 else ([3, 0, 0, 3, 1]:List (Fin 4)).getD (n+(n-4)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨1,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 13) (n-4) (by omega) 3 (⟨1,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 1+(n-4)<n+1;omega)]
  change (if 1+(n-4)+5<n+1 then 0 else ([3, 0, 0, 3, 1]:List (Fin 4)).getD (1+(n-4)+5-(n+1)) 0) +3 = _
  rw [if_neg (by omega),show 1+(n-4)+5-(n+1)=1 by omega]
  rfl

theorem c_13_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 13 (n-3) q)):
    Facts 13 (phase n 13 (n-3) q) := by
  have L:phase n 13 (n-3) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n-3)) (bWord n 13)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 13) (n-3) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-3)<n+1;omega)]
    change (if n+(n-3)-(n+1)+5<n+1 then 0 else ([3, 0, 0, 3, 1]:List (Fin 4)).getD (n+(n-3)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-3)-(n+1)+5-(n+1)=0 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨2,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 13) (n-3) (by omega) 0 (⟨2,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 2+(n-3)<n+1;omega)]
  change (if 2+(n-3)+5<n+1 then 0 else ([3, 0, 0, 3, 1]:List (Fin 4)).getD (2+(n-3)+5-(n+1)) 0) +0 = _
  rw [if_neg (by omega),show 2+(n-3)+5-(n+1)=3 by omega]
  rfl

theorem c_13_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 13 (n-2) q)):
    Facts 13 (phase n 13 (n-2) q) := by
  have L:phase n 13 (n-2) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 13)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 13) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+5<n+1 then 0 else ([3, 0, 0, 3, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-2)-(n+1)+5-(n+1)=1 by omega]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨0,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 13) (n-2) (by omega) 3 (⟨0,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 0+(n-2)<n+1;omega)]
  change (if 0+(n-2)+5<n+1 then 0 else ([3, 0, 0, 3, 1]:List (Fin 4)).getD (0+(n-2)+5-(n+1)) 0) +3 = _
  rw [if_neg (by omega),show 0+(n-2)+5-(n+1)=2 by omega]
  rfl

theorem c_13_3 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 13 (n-1) q)):
    Facts 13 (phase n 13 (n-1) q) := by
  have L:phase n 13 (n-1) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 13)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 13) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+5<n+1 then 0 else ([3, 0, 0, 3, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+5-(n+1)=2 by omega]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨n-2,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 13) (n-1) (by omega) 3 (⟨n-2,by omega⟩:Fin (n+1))]
  rw [dif_neg (by change ¬n-2+(n-1)<n+1;omega)]
  change (if n-2+(n-1)-(n+1)+5<n+1 then 0 else ([3, 0, 0, 3, 1]:List (Fin 4)).getD (n-2+(n-1)-(n+1)+5-(n+1)) 0) +1 +3 = _
  rw [if_neg (by omega),show n-2+(n-1)-(n+1)+5-(n+1)=0 by omega]
  rfl

theorem c_13_4 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 13 (n) q)):
    Facts 13 (phase n 13 (n) q) := by
  have L:phase n 13 (n) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 13)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 13) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+5<n+1 then 0 else ([3, 0, 0, 3, 1]:List (Fin 4)).getD (n+(n)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+5-(n+1)=3 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  constructor
  · intro _
    decide
  · intro j M
    have V:=M.2.2.1
    unfold phase at V
    rw [shift_at (bWord n 13) (n) (by omega)] at V
    unfold bWord tailD at V
    simp only [bSeed,Fin.val_mk,List.length_cons,List.length_nil,Nat.reduceAdd] at V
    have hj:=j.isLt

    all_goals by_cases h0:j.val=0 <;> (try omega)

    all_goals by_cases h1:j.val=1 <;> (try omega)

    all_goals by_cases h2:j.val=2 <;> (try omega)

    all_goals by_cases h3:j.val=3 <;> (try omega)

    all_goals by_cases h4:j.val=4 <;> (try omega)

    all_goals by_cases hN0:j.val=n-0 <;> (try omega)

    all_goals by_cases hN1:j.val=n-1 <;> (try omega)

    all_goals by_cases hN2:j.val=n-2 <;> (try omega)

    all_goals by_cases hN3:j.val=n-3 <;> (try omega)

    all_goals by_cases hN4:j.val=n-4 <;> (try omega)

    all_goals simp [h0,h1,h2,h3,h4,hN0,hN1,hN2,hN3,hN4] at V
    all_goals (try split_ifs at V) <;> (try omega) <;> (try simp (disch := omega) only [idxLeft,idxWrap,idxWrap0,Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub] at V) <;> (try omega) <;> contradiction

theorem c_14_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 14 (n-4) q)):
    Facts 14 (phase n 14 (n-4) q) := by
  have L:phase n 14 (n-4) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-4)) (bWord n 14)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 14) (n-4) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-4)<n+1;omega)]
    change (if n+(n-4)-(n+1)+5<n+1 then 0 else ([1, 2, 0, 3, 1]:List (Fin 4)).getD (n+(n-4)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨2,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 14) (n-4) (by omega) 3 (⟨2,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 2+(n-4)<n+1;omega)]
  change (if 2+(n-4)+5<n+1 then 0 else ([1, 2, 0, 3, 1]:List (Fin 4)).getD (2+(n-4)+5-(n+1)) 0) +3 = _
  rw [if_neg (by omega),show 2+(n-4)+5-(n+1)=2 by omega]
  rfl

theorem c_14_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 14 (n-3) q)):
    Facts 14 (phase n 14 (n-3) q) := by
  have L:phase n 14 (n-3) q (Fin.last n) = 2+q := by
    unfold phase
    change translateQ ((F n^(n-3)) (bWord n 14)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 14) (n-3) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-3)<n+1;omega)]
    change (if n+(n-3)-(n+1)+5<n+1 then 0 else ([1, 2, 0, 3, 1]:List (Fin 4)).getD (n+(n-3)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-3)-(n+1)+5-(n+1)=0 by omega]
    rfl
  have Q:q=2:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨3,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 14) (n-3) (by omega) 2 (⟨3,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 3+(n-3)<n+1;omega)]
  change (if 3+(n-3)+5<n+1 then 0 else ([1, 2, 0, 3, 1]:List (Fin 4)).getD (3+(n-3)+5-(n+1)) 0) +2 = _
  rw [if_neg (by omega),show 3+(n-3)+5-(n+1)=4 by omega]
  rfl

theorem c_14_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 14 (n-2) q)):
    Facts 14 (phase n 14 (n-2) q) := by
  have L:phase n 14 (n-2) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 14)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 14) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+5<n+1 then 0 else ([1, 2, 0, 3, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-2)-(n+1)+5-(n+1)=1 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨n-1,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 14) (n-2) (by omega) 1 (⟨n-1,by omega⟩:Fin (n+1))]
  rw [dif_neg (by change ¬n-1+(n-2)<n+1;omega)]
  change (if n-1+(n-2)-(n+1)+5<n+1 then 0 else ([1, 2, 0, 3, 1]:List (Fin 4)).getD (n-1+(n-2)-(n+1)+5-(n+1)) 0) +1 +1 = _
  rw [if_neg (by omega),show n-1+(n-2)-(n+1)+5-(n+1)=0 by omega]
  rfl

theorem c_14_3 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 14 (n-1) q)):
    Facts 14 (phase n 14 (n-1) q) := by
  have L:phase n 14 (n-1) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 14)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 14) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+5<n+1 then 0 else ([1, 2, 0, 3, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+5-(n+1)=2 by omega]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 14 (n-1) 3 (⟨0,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 14) (n-1) (by omega) 3 (⟨0,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 0+(n-1)<n+1;omega)]
    change (if 0+(n-1)+5<n+1 then 0 else ([1, 2, 0, 3, 1]:List (Fin 4)).getD (0+(n-1)+5-(n+1)) 0) +3 = _
    rw [if_neg (by omega),show 0+(n-1)+5-(n+1)=3 by omega]
    rfl
  have F:phase n 14 (n-1) 3 (⟨n-1,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 14) (n-1) (by omega) 3 (⟨n-1,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n-1+(n-1)<n+1;omega)]
    change (if n-1+(n-1)-(n+1)+5<n+1 then 0 else ([1, 2, 0, 3, 1]:List (Fin 4)).getD (n-1+(n-1)-(n+1)+5-(n+1)) 0) +1 +3 = _
    rw [if_neg (by omega),show n-1+(n-1)-(n+1)+5-(n+1)=1 by omega]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 0=n-1 at KK
  omega

theorem c_14_4 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 14 (n) q)):
    Facts 14 (phase n 14 (n) q) := by
  have L:phase n 14 (n) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 14)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 14) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+5<n+1 then 0 else ([1, 2, 0, 3, 1]:List (Fin 4)).getD (n+(n)-(n+1)+5-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+5-(n+1)=3 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨n-2,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 14) (n) (by omega) 0 (⟨n-2,by omega⟩:Fin (n+1))]
  rw [dif_neg (by change ¬n-2+(n)<n+1;omega)]
  change (if n-2+(n)-(n+1)+5<n+1 then 0 else ([1, 2, 0, 3, 1]:List (Fin 4)).getD (n-2+(n)-(n+1)+5-(n+1)) 0) +1 +0 = _
  rw [if_neg (by omega),show n-2+(n)-(n+1)+5-(n+1)=1 by omega]
  rfl

theorem c_15_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 15 (n-3) q)):
    Facts 15 (phase n 15 (n-3) q) := by
  have L:phase n 15 (n-3) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-3)) (bWord n 15)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 15) (n-3) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-3)<n+1;omega)]
    change (if n+(n-3)-(n+1)+4<n+1 then 0 else ([2, 0, 3, 1]:List (Fin 4)).getD (n+(n-3)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨1,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 15) (n-3) (by omega) 3 (⟨1,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 1+(n-3)<n+1;omega)]
  change (if 1+(n-3)+4<n+1 then 0 else ([2, 0, 3, 1]:List (Fin 4)).getD (1+(n-3)+4-(n+1)) 0) +3 = _
  rw [if_neg (by omega),show 1+(n-3)+4-(n+1)=1 by omega]
  rfl

theorem c_15_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 15 (n-2) q)):
    Facts 15 (phase n 15 (n-2) q) := by
  have L:phase n 15 (n-2) q (Fin.last n) = 3+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 15)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 15) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+4<n+1 then 0 else ([2, 0, 3, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-2)-(n+1)+4-(n+1)=0 by omega]
    rfl
  have Q:q=1:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 15 (n-2) 1 (⟨2,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 15) (n-2) (by omega) 1 (⟨2,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 2+(n-2)<n+1;omega)]
    change (if 2+(n-2)+4<n+1 then 0 else ([2, 0, 3, 1]:List (Fin 4)).getD (2+(n-2)+4-(n+1)) 0) +1 = _
    rw [if_neg (by omega),show 2+(n-2)+4-(n+1)=3 by omega]
    rfl
  have F:phase n 15 (n-2) 1 (⟨3,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 15) (n-2) (by omega) 1 (⟨3,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬3+(n-2)<n+1;omega)]
    change (if 3+(n-2)-(n+1)+4<n+1 then 0 else ([2, 0, 3, 1]:List (Fin 4)).getD (3+(n-2)-(n+1)+4-(n+1)) 0) +1 +1 = _
    rw [if_pos (by omega)]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 2=3 at KK
  omega

theorem c_15_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 15 (n-1) q)):
    Facts 15 (phase n 15 (n-1) q) := by
  have L:phase n 15 (n-1) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 15)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 15) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+4<n+1 then 0 else ([2, 0, 3, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+4-(n+1)=1 by omega]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  have E:phase n 15 (n-1) 3 (⟨0,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 15) (n-1) (by omega) 3 (⟨0,by omega⟩:Fin (n+1))]
    rw [dif_pos (by change 0+(n-1)<n+1;omega)]
    change (if 0+(n-1)+4<n+1 then 0 else ([2, 0, 3, 1]:List (Fin 4)).getD (0+(n-1)+4-(n+1)) 0) +3 = _
    rw [if_neg (by omega),show 0+(n-1)+4-(n+1)=2 by omega]
    rfl
  have F:phase n 15 (n-1) 3 (⟨n-1,by omega⟩:Fin (n+1))=2:=by
    unfold phase
    rw [shift_at (bWord n 15) (n-1) (by omega) 3 (⟨n-1,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n-1+(n-1)<n+1;omega)]
    change (if n-1+(n-1)-(n+1)+4<n+1 then 0 else ([2, 0, 3, 1]:List (Fin 4)).getD (n-1+(n-1)-(n+1)+4-(n+1)) 0) +1 +3 = _
    rw [if_neg (by omega),show n-1+(n-1)-(n+1)+4-(n+1)=0 by omega]
    rfl
  have K:=H.2.2 _ _ E F
  have KK:=congrArg Fin.val K
  change 0=n-1 at KK
  omega

theorem c_15_3 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 15 (n) q)):
    Facts 15 (phase n 15 (n) q) := by
  have L:phase n 15 (n) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 15)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 15) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+4<n+1 then 0 else ([2, 0, 3, 1]:List (Fin 4)).getD (n+(n)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+4-(n+1)=2 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨n-2,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 15) (n) (by omega) 0 (⟨n-2,by omega⟩:Fin (n+1))]
  rw [dif_neg (by change ¬n-2+(n)<n+1;omega)]
  change (if n-2+(n)-(n+1)+4<n+1 then 0 else ([2, 0, 3, 1]:List (Fin 4)).getD (n-2+(n)-(n+1)+4-(n+1)) 0) +1 +0 = _
  rw [if_neg (by omega),show n-2+(n)-(n+1)+4-(n+1)=0 by omega]
  rfl

theorem c_16_0 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 16 (n-3) q)):
    Facts 16 (phase n 16 (n-3) q) := by
  have L:phase n 16 (n-3) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-3)) (bWord n 16)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 16) (n-3) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-3)<n+1;omega)]
    change (if n+(n-3)-(n+1)+4<n+1 then 0 else ([3, 0, 3, 1]:List (Fin 4)).getD (n+(n-3)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_pos (by omega)]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨1,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 16) (n-3) (by omega) 3 (⟨1,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 1+(n-3)<n+1;omega)]
  change (if 1+(n-3)+4<n+1 then 0 else ([3, 0, 3, 1]:List (Fin 4)).getD (1+(n-3)+4-(n+1)) 0) +3 = _
  rw [if_neg (by omega),show 1+(n-3)+4-(n+1)=1 by omega]
  rfl

theorem c_16_1 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 16 (n-2) q)):
    Facts 16 (phase n 16 (n-2) q) := by
  have L:phase n 16 (n-2) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n-2)) (bWord n 16)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 16) (n-2) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-2)<n+1;omega)]
    change (if n+(n-2)-(n+1)+4<n+1 then 0 else ([3, 0, 3, 1]:List (Fin 4)).getD (n+(n-2)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-2)-(n+1)+4-(n+1)=0 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨1,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 16) (n-2) (by omega) 0 (⟨1,by omega⟩:Fin (n+1))]
  rw [dif_pos (by change 1+(n-2)<n+1;omega)]
  change (if 1+(n-2)+4<n+1 then 0 else ([3, 0, 3, 1]:List (Fin 4)).getD (1+(n-2)+4-(n+1)) 0) +0 = _
  rw [if_neg (by omega),show 1+(n-2)+4-(n+1)=2 by omega]
  rfl

theorem c_16_2 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 16 (n-1) q)):
    Facts 16 (phase n 16 (n-1) q) := by
  have L:phase n 16 (n-1) q (Fin.last n) = 1+q := by
    unfold phase
    change translateQ ((F n^(n-1)) (bWord n 16)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 16) (n-1) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n-1)<n+1;omega)]
    change (if n+(n-1)-(n+1)+4<n+1 then 0 else ([3, 0, 3, 1]:List (Fin 4)).getD (n+(n-1)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n-1)-(n+1)+4-(n+1)=1 by omega]
    rfl
  have Q:q=3:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  exfalso
  apply H.2.1 (⟨n-1,by omega⟩:Fin (n+1))
  unfold phase
  rw [shift_at (bWord n 16) (n-1) (by omega) 3 (⟨n-1,by omega⟩:Fin (n+1))]
  rw [dif_neg (by change ¬n-1+(n-1)<n+1;omega)]
  change (if n-1+(n-1)-(n+1)+4<n+1 then 0 else ([3, 0, 3, 1]:List (Fin 4)).getD (n-1+(n-1)-(n+1)+4-(n+1)) 0) +1 +3 = _
  rw [if_neg (by omega),show n-1+(n-1)-(n+1)+4-(n+1)=0 by omega]
  rfl

theorem c_16_3 {n:Nat} (hn:8≤n) (q:Fin 4) (H:Admissible (phase n 16 (n) q)):
    Facts 16 (phase n 16 (n) q) := by
  have L:phase n 16 (n) q (Fin.last n) = 0+q := by
    unfold phase
    change translateQ ((F n^(n)) (bWord n 16)) q (⟨n,by omega⟩:Fin (n+1)) = _
    rw [shift_at (bWord n 16) (n) (by omega) q (⟨n,by omega⟩:Fin (n+1))]
    rw [dif_neg (by change ¬n+(n)<n+1;omega)]
    change (if n+(n)-(n+1)+4<n+1 then 0 else ([3, 0, 3, 1]:List (Fin 4)).getD (n+(n)-(n+1)+4-(n+1)) 0) +1 +q = _
    rw [if_neg (by omega),show n+(n)-(n+1)+4-(n+1)=2 by omega]
    rfl
  have Q:q=0:=by
    have K:=H.1
    rw [L] at K
    fin_cases q <;> simp_all
  subst q

  constructor
  · intro _
    decide
  · intro j M
    have V:=M.2.2.1
    unfold phase at V
    rw [shift_at (bWord n 16) (n) (by omega)] at V
    unfold bWord tailD at V
    simp only [bSeed,Fin.val_mk,List.length_cons,List.length_nil,Nat.reduceAdd] at V
    have hj:=j.isLt

    all_goals by_cases h0:j.val=0 <;> (try omega)

    all_goals by_cases h1:j.val=1 <;> (try omega)

    all_goals by_cases h2:j.val=2 <;> (try omega)

    all_goals by_cases h3:j.val=3 <;> (try omega)

    all_goals by_cases h4:j.val=4 <;> (try omega)

    all_goals by_cases hN0:j.val=n-0 <;> (try omega)

    all_goals by_cases hN1:j.val=n-1 <;> (try omega)

    all_goals by_cases hN2:j.val=n-2 <;> (try omega)

    all_goals by_cases hN3:j.val=n-3 <;> (try omega)

    all_goals by_cases hN4:j.val=n-4 <;> (try omega)

    all_goals simp [h0,h1,h2,h3,h4,hN0,hN1,hN2,hN3,hN4] at V
    all_goals (try split_ifs at V) <;> (try omega) <;> (try simp (disch := omega) only [idxLeft,idxWrap,idxWrap0,Nat.sub_sub,Nat.add_assoc,idx,Nat.reduceAdd,Nat.reduceSub] at V) <;> (try omega) <;> contradiction


theorem phase_facts {n:Nat} (hn:8≤n) (b:Fin 17) (r:Nat) (hr:r<n+1) (q:Fin 4)
    (H:Admissible (phase n b r q)):Facts b (phase n b r q) := by
  have E:=boundary_phase_cut hn b r hr q H
  rcases E with E|E
  · subst r;exact False.elim (zero_cut_impossible hn b q H)
  · fin_cases b

    · change n+1-2≤r at E

      by_cases J:r=n-1
      · subst r;exact c_0_0 hn q H
      ·

        have J:r=n:=by omega
        subst r;exact c_0_1 hn q H

    · change n+1-4≤r at E

      by_cases J:r=n-3
      · subst r;exact c_1_0 hn q H
      ·

        by_cases J:r=n-2
        · subst r;exact c_1_1 hn q H
        ·

          by_cases J:r=n-1
          · subst r;exact c_1_2 hn q H
          ·

            have J:r=n:=by omega
            subst r;exact c_1_3 hn q H

    · change n+1-5≤r at E

      by_cases J:r=n-4
      · subst r;exact c_2_0 hn q H
      ·

        by_cases J:r=n-3
        · subst r;exact c_2_1 hn q H
        ·

          by_cases J:r=n-2
          · subst r;exact c_2_2 hn q H
          ·

            by_cases J:r=n-1
            · subst r;exact c_2_3 hn q H
            ·

              have J:r=n:=by omega
              subst r;exact c_2_4 hn q H

    · change n+1-4≤r at E

      by_cases J:r=n-3
      · subst r;exact c_3_0 hn q H
      ·

        by_cases J:r=n-2
        · subst r;exact c_3_1 hn q H
        ·

          by_cases J:r=n-1
          · subst r;exact c_3_2 hn q H
          ·

            have J:r=n:=by omega
            subst r;exact c_3_3 hn q H

    · change n+1-4≤r at E

      by_cases J:r=n-3
      · subst r;exact c_4_0 hn q H
      ·

        by_cases J:r=n-2
        · subst r;exact c_4_1 hn q H
        ·

          by_cases J:r=n-1
          · subst r;exact c_4_2 hn q H
          ·

            have J:r=n:=by omega
            subst r;exact c_4_3 hn q H

    · change n+1-3≤r at E

      by_cases J:r=n-2
      · subst r;exact c_5_0 hn q H
      ·

        by_cases J:r=n-1
        · subst r;exact c_5_1 hn q H
        ·

          have J:r=n:=by omega
          subst r;exact c_5_2 hn q H

    · change n+1-3≤r at E

      by_cases J:r=n-2
      · subst r;exact c_6_0 hn q H
      ·

        by_cases J:r=n-1
        · subst r;exact c_6_1 hn q H
        ·

          have J:r=n:=by omega
          subst r;exact c_6_2 hn q H

    · change n+1-4≤r at E

      by_cases J:r=n-3
      · subst r;exact c_7_0 hn q H
      ·

        by_cases J:r=n-2
        · subst r;exact c_7_1 hn q H
        ·

          by_cases J:r=n-1
          · subst r;exact c_7_2 hn q H
          ·

            have J:r=n:=by omega
            subst r;exact c_7_3 hn q H

    · change n+1-5≤r at E

      by_cases J:r=n-4
      · subst r;exact c_8_0 hn q H
      ·

        by_cases J:r=n-3
        · subst r;exact c_8_1 hn q H
        ·

          by_cases J:r=n-2
          · subst r;exact c_8_2 hn q H
          ·

            by_cases J:r=n-1
            · subst r;exact c_8_3 hn q H
            ·

              have J:r=n:=by omega
              subst r;exact c_8_4 hn q H

    · change n+1-5≤r at E

      by_cases J:r=n-4
      · subst r;exact c_9_0 hn q H
      ·

        by_cases J:r=n-3
        · subst r;exact c_9_1 hn q H
        ·

          by_cases J:r=n-2
          · subst r;exact c_9_2 hn q H
          ·

            by_cases J:r=n-1
            · subst r;exact c_9_3 hn q H
            ·

              have J:r=n:=by omega
              subst r;exact c_9_4 hn q H

    · change n+1-4≤r at E

      by_cases J:r=n-3
      · subst r;exact c_10_0 hn q H
      ·

        by_cases J:r=n-2
        · subst r;exact c_10_1 hn q H
        ·

          by_cases J:r=n-1
          · subst r;exact c_10_2 hn q H
          ·

            have J:r=n:=by omega
            subst r;exact c_10_3 hn q H

    · change n+1-3≤r at E

      by_cases J:r=n-2
      · subst r;exact c_11_0 hn q H
      ·

        by_cases J:r=n-1
        · subst r;exact c_11_1 hn q H
        ·

          have J:r=n:=by omega
          subst r;exact c_11_2 hn q H

    · change n+1-5≤r at E

      by_cases J:r=n-4
      · subst r;exact c_12_0 hn q H
      ·

        by_cases J:r=n-3
        · subst r;exact c_12_1 hn q H
        ·

          by_cases J:r=n-2
          · subst r;exact c_12_2 hn q H
          ·

            by_cases J:r=n-1
            · subst r;exact c_12_3 hn q H
            ·

              have J:r=n:=by omega
              subst r;exact c_12_4 hn q H

    · change n+1-5≤r at E

      by_cases J:r=n-4
      · subst r;exact c_13_0 hn q H
      ·

        by_cases J:r=n-3
        · subst r;exact c_13_1 hn q H
        ·

          by_cases J:r=n-2
          · subst r;exact c_13_2 hn q H
          ·

            by_cases J:r=n-1
            · subst r;exact c_13_3 hn q H
            ·

              have J:r=n:=by omega
              subst r;exact c_13_4 hn q H

    · change n+1-5≤r at E

      by_cases J:r=n-4
      · subst r;exact c_14_0 hn q H
      ·

        by_cases J:r=n-3
        · subst r;exact c_14_1 hn q H
        ·

          by_cases J:r=n-2
          · subst r;exact c_14_2 hn q H
          ·

            by_cases J:r=n-1
            · subst r;exact c_14_3 hn q H
            ·

              have J:r=n:=by omega
              subst r;exact c_14_4 hn q H

    · change n+1-4≤r at E

      by_cases J:r=n-3
      · subst r;exact c_15_0 hn q H
      ·

        by_cases J:r=n-2
        · subst r;exact c_15_1 hn q H
        ·

          by_cases J:r=n-1
          · subst r;exact c_15_2 hn q H
          ·

            have J:r=n:=by omega
            subst r;exact c_15_3 hn q H

    · change n+1-4≤r at E

      by_cases J:r=n-3
      · subst r;exact c_16_0 hn q H
      ·

        by_cases J:r=n-2
        · subst r;exact c_16_1 hn q H
        ·

          by_cases J:r=n-1
          · subst r;exact c_16_2 hn q H
          ·

            have J:r=n:=by omega
            subst r;exact c_16_3 hn q H

end QuaternaryBoundaryClass
#print axioms QuaternaryBoundaryClass.phase_facts
