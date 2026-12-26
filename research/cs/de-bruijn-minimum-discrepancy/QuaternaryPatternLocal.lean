import QuaternaryPattern
namespace QuaternaryPatternLocal
open Equiv Equiv.Perm QuaternaryRegister QuaternaryGreedy QuaternaryExtension QuaternaryDelta QuaternaryEditReach QuaternarySupport QuaternarySparse QuaternaryProper QuaternaryForced QuaternaryMarker QuaternaryMarkerUnique QuaternaryColorAssign QuaternaryPattern QuaternarySevenIndex
set_option maxHeartbeats 0

theorem val1 {n:Nat} (hn:8≤n) (i:Fin (n+1)) : (i+1).val=if i.val=n then 0 else i.val+1 := val_next (by omega) i
theorem valm {n:Nat} (hn:8≤n) (i:Fin (n+1)) : (i-1).val=if i.val=0 then n else i.val-1 := val_prev (by omega) i
theorem val2 {n:Nat} (hn:8≤n) (i:Fin (n+1)) : (i+2).val=if i.val+2<n+1 then i.val+2 else i.val+2-(n+1) := by
  rw [Fin.val_add]
  have H:(2:Fin (n+1)).val=2:=by change 2%(n+1)=2;exact Nat.mod_eq_of_lt (by omega)
  rw [H]
  split
  · rename_i h;exact Nat.mod_eq_of_lt h
  · rename_i h
    calc
      (i.val+2)%(n+1)=(n+1+(i.val+2-(n+1)))%(n+1):=by congr 1;have hi:=i.isLt;omega
      _=i.val+2-(n+1):=by rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by have hi:=i.isLt;omega)]

theorem marker22_after {n:Nat} (hn:8≤n) {s:State n} {i:Fin (n+1)} (H:Mark s i)
    (A:delta s i=2) (B:delta s (i+1)=2): delta s (i+2)≠1 := by
  have hi:i.val<n:=by
    have K:=i.isLt;by_contra! Hn;exact marker_last_ne H (Fin.ext (by simp;omega))
  have J:i+1≠0:=by
    intro E;have V:=congrArg Fin.val E;rw [val1 hn,if_neg (by omega)] at V;simp at V
  have K:s (i+1)=0:=by
    rw [delta_cyclic (by omega),add_sub_cancel_right,if_neg J,sub_zero,H.2.2.1] at B
    have E:2-s (i+1)=2:=B
    rcases H.2.2.2 (i+1) (succ_ne (by omega) i) with V|V
    · exact V
    · rw [V] at E;contradiction
  have E:i+2-1=i+1:=by
    have T:(1:Fin (n+1))+1=2:=by
      apply Fin.ext
      simp [Fin.val_add,Nat.mod_eq_of_lt (show 1<n+1 by omega),Nat.mod_eq_of_lt (show 2<n+1 by omega)]
    rw [←T,←add_assoc,add_sub_cancel_right]
  rw [delta_cyclic (by omega),E,K]
  have V:i+2≠i:=QuaternaryConnectivity.plus2_ne_self (by omega) i
  rcases H.2.2.2 (i+2) V with W|W <;> rw [W] <;> split <;> decide

theorem marker21_before {n:Nat} (hn:8≤n) {s:State n} {i:Fin (n+1)} (H:Mark s i)
    (A:delta s i=2) (B:delta s (i+1)=1):delta s (i-1)≠2 := by
  have K:s (i-1)=0:=by
    rw [delta_cyclic (by omega),if_neg H.1,sub_zero,H.2.2.1] at A
    rcases H.2.2.2 (i-1) (QuaternaryConnectivity.minus_ne_self (by omega) i) with V|V
    · exact V
    · rw [V] at A;contradiction
  rw [delta_cyclic (by omega),K,sub_zero]
  by_cases E:i-1=0
  · rw [E,if_pos rfl]
    have J:((0:Fin (n+1))-1)=Fin.last n:=by apply Fin.ext;rw [valm hn];simp
    rw [J,H.2.1];decide
  · rw [if_neg E,sub_zero]
    have J:i-1-1≠i:=by
      intro E
      have H2:=congrArg (fun j:Fin (n+1)=>j+1+1) E
      have E':i=i+2:=by
        rw [show i-1-1+1+1=i by abel] at H2
        have T:i+1+1=i+2:=by rw [add_assoc];congr;apply Fin.ext;simp [Fin.val_add,Nat.mod_eq_of_lt (show 1<n+1 by omega),Nat.mod_eq_of_lt (show 2<n+1 by omega)]
        rwa [T] at H2
      exact QuaternaryConnectivity.plus2_ne_self (by omega) i E'.symm
    rcases H.2.2.2 _ J with V|V <;> rw [V] <;> decide

theorem B_val2 {n v:Nat} (hv:3≤v) (i:Fin (n+1)) :
    spineD n 1 v i=2 ↔ i.val=0∨i.val=v := by
  unfold spineD
  simp only [show (1:Fin 3)≠0 by decide,if_false,show (1:Fin 3)=1 from rfl,if_true,show (1:Fin 3)≠2 by decide,and_false]
  split_ifs <;> first | tauto | decide

theorem B_val3 {n v:Nat} (hv:3≤v) (i:Fin (n+1)) :
    spineD n 1 v i=3 ↔ i.val=v+1 := by
  unfold spineD
  simp only [show (1:Fin 3)≠0 by decide,if_false,show (1:Fin 3)=1 from rfl,if_true,show (1:Fin 3)≠2 by decide,and_false]
  split_ifs <;> first | omega | simp_all

theorem B_no1 {n v:Nat} (i:Fin (n+1)) : spineD n 1 v i≠1 := by
  simp [spineD]
  split_ifs <;> decide

theorem B_no_pair {n v:Nat} (hn:8≤n) (H:spineRange n 1 v) (i:Fin (n+1)):
    ¬((spineD n 1 v i=2∧spineD n 1 v (i+1)=2)∨
      (spineD n 1 v i=2∧spineD n 1 v (i+1)=1)∨
      (spineD n 1 v i=3∧spineD n 1 v (i+1)=2)∨
      (spineD n 1 v i=3∧spineD n 1 v (i+1)=1)) := by
  have hv:=H.1
  have hV:v≤n-3:=by simpa [spineRange] using H.2
  intro K
  rcases K with ⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  · rw [B_val2 hv] at A B
    rw [val1 hn,if_neg (by rcases A with A|A <;> omega)] at B
    rcases A with A|A <;> rcases B with B|B <;> omega
  · exact B_no1 _ B
  · rw [B_val3 hv] at A
    rw [B_val2 hv,val1 hn,if_neg (by omega)] at B
    rcases B with B|B <;> omega
  · exact B_no1 _ B

theorem C_val2 {n v:Nat} (hv:3≤v) (i:Fin (n+1)):
    spineD n 2 v i=2↔i.val=0∨i.val=v∨i.val=v+1:=by
  unfold spineD
  simp only [show (2:Fin 3)≠0 by decide,if_false,show (2:Fin 3)≠1 by decide,show (2:Fin 3)=2 from rfl,and_true,if_true]
  split_ifs <;> first | tauto | simp_all

theorem C_val1 {n v:Nat} (hv:3≤v) (i:Fin (n+1)):
    spineD n 2 v i=1↔i.val=v+2:=by
  unfold spineD
  simp only [show (2:Fin 3)≠0 by decide,if_false,show (2:Fin 3)≠1 by decide,show (2:Fin 3)=2 from rfl,and_true,if_true]
  split_ifs <;> first | omega | simp_all

theorem C_no3 {n v:Nat} (i:Fin (n+1)) : spineD n 2 v i≠3 := by
  simp [spineD]
  split_ifs <;> decide

theorem C_pair_context {n v:Nat} (hn:8≤n) (H:spineRange n 2 v) (i:Fin (n+1)):
    (spineD n 2 v i=2∧spineD n 2 v (i+1)=2→spineD n 2 v (i+2)=1)∧
    (spineD n 2 v i=2∧spineD n 2 v (i+1)=1→spineD n 2 v (i-1)=2)∧
    spineD n 2 v i≠3 := by
  have hv:=H.1
  have hV:v≤n-3:=by simpa [spineRange] using H.2
  refine ⟨?_,?_,C_no3 _⟩
  · rintro ⟨A,B⟩
    rw [C_val2 hv] at A B
    rw [val1 hn,if_neg (by rcases A with A|A|A <;> omega)] at B
    have I:i.val=v:=by rcases A with A|A|A <;> rcases B with B|B|B <;> omega
    rw [C_val1 hv,val2 hn,if_pos (by omega)]
    omega
  · rintro ⟨A,B⟩
    rw [C_val2 hv] at A
    rw [C_val1 hv,val1 hn,if_neg (by rcases A with A|A|A <;> omega)] at B
    have I:i.val=v+1:=by omega
    rw [C_val2 hv,valm hn,if_neg (by omega)]
    exact Or.inr (Or.inl (by omega))

end QuaternaryPatternLocal
#print axioms QuaternaryPatternLocal.B_no_pair
#print axioms QuaternaryPatternLocal.C_pair_context
