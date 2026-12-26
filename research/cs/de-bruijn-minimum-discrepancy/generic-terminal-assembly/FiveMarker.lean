import FiveWeights
import FiveFree
import Mathlib.Tactic
namespace FiveMarker
open Equiv Equiv.Perm FiveRegister FiveWeights

/-- A single leading 3, no other 3 or 4, and every tail letter
    has another occurrence. -/
def Marker {n:Nat} (s:State n):Prop :=
    s 0=3 ∧ (∀ i,i≠0→(s i).val≤2) ∧
    ∀ i,i≠0→∃ j,j≠i∧s j=s i

/-- A marker representative is unique under register phase and
    alphabet translation: the repeated first tail letter would
    necessarily create either a second marker or a forbidden 4. -/
theorem unique_phase {n:Nat} {s:State n} (hs:Marker s)
    (r:Nat) (hr:r<n+1) (q:Fin 5)
    (ht:Marker (translateFive ((F n^r) s) q)) : r=0 ∧ q=0 := by
  let t := translateFive ((F n^r) s) q
  have Hhead : t 0=3:=ht.1
  change (F n^r) s 0+q=3 at Hhead
  rw [pow_index s r (by omega)] at Hhead
  rw [dif_pos (by simpa using hr)] at Hhead
  have Head : s ⟨r,hr⟩+q=3 := by simpa using Hhead
  by_cases R:r=0
  · subst r
    change s 0+q=3 at Head
    rw [hs.1] at Head
    have Q:q=0:=add_left_cancel (show (3:Fin 5)+q=3+0 by simpa using Head)
    exact ⟨rfl,Q⟩
  · let i:Fin (n+1):=⟨r,hr⟩
    have hi:i≠0:=fun E=>R (congrArg Fin.val E)
    obtain ⟨j,hj,hji⟩:=hs.2.2 i hi
    have hne:j.val≠r:=fun E=>hj (Fin.ext E)
    by_cases hgt:r<j.val
    · let p:Fin (n+1):=⟨j.val-r,by have :=j.isLt;omega⟩
      have hp:p≠0:=fun E=>by have V:=congrArg Fin.val E;change j.val-r=0 at V;omega
      have H:t p=3:=by
        change (F n^r) s p+q=3
        rw [pow_index s r (by omega),dif_pos (by have :=j.isLt;change j.val-r+r<n+1;omega)]
        have E:(⟨p.val+r,by have :=j.isLt;change j.val-r+r<n+1;omega⟩:Fin (n+1))=j:=Fin.ext (by change j.val-r+r=j.val;omega)
        rw [E,hji]
        exact Head
      have V:=ht.2.1 p hp
      change (t p).val≤2 at V
      rw [H] at V
      omega
    · let p:Fin (n+1):=⟨j.val+(n+1)-r,by omega⟩
      have hp:p≠0:=fun E=>by have V:=congrArg Fin.val E;change j.val+(n+1)-r=0 at V;omega
      have H:t p=4:=by
        change (F n^r) s p+q=4
        rw [pow_index s r (by omega),dif_neg (by change ¬j.val+(n+1)-r+r<n+1;omega)]
        have E:(⟨p.val+r-(n+1),by have :=j.isLt;change j.val+(n+1)-r+r-(n+1)<n+1;omega⟩:Fin (n+1))=j:=Fin.ext (by change j.val+(n+1)-r+r-(n+1)=j.val;omega)
        rw [E,hji]
        calc
          s i+1+q=s i+q+1:=by abel
          _=4:=by rw [Head];decide
      have V:=ht.2.1 p hp
      change (t p).val≤2 at V
      rw [H] at V
      omega

theorem phase_form {n:Nat} (s:State n) (k:Nat) :
    ∃ (r:Nat) (hr:r<n+1) (q:Fin 5),
      (F n^k) s=translateFive ((F n^r) s) q := by
  let r:=k%(n+1)
  let b:=k/(n+1)
  refine ⟨r,Nat.mod_lt _ (by omega),⟨b%5,Nat.mod_lt _ (by decide)⟩,?_⟩
  have E:(n+1)*b+r=k:=by dsimp [r,b];exact Nat.div_add_mod k (n+1)
  rw [←E,pow_add,Equiv.Perm.mul_apply,pow_blocks]

theorem marker_unique {n:Nat} {s t:State n} (hs:Marker s) (ht:Marker t)
    (H:(F n).SameCycle s t) : s=t := by
  obtain ⟨k,hk⟩:=H.exists_nat_pow_eq
  obtain ⟨r,hr,q,E⟩:=phase_form s k
  have J:=unique_phase hs r hr q (by rwa [←E,hk])
  rcases J with ⟨rfl,rfl⟩
  rw [E] at hk
  exact (by funext i; simp [translateFive] : translateFive s 0=s).symm.trans (by simpa only [pow_zero,Equiv.Perm.one_apply] using hk)
end FiveMarker
#print axioms FiveMarker.marker_unique
