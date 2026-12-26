import QuaternaryConnectivity
import QuaternaryNormalize
namespace QuaternaryPattern
open Equiv Equiv.Perm QuaternaryRegister QuaternaryGreedy QuaternaryExtension QuaternaryDelta QuaternaryEditReach QuaternarySupport QuaternarySparse QuaternaryProper QuaternaryForced QuaternaryMarker QuaternaryMarkerUnique QuaternaryColorAssign
open scoped BigOperators
set_option maxHeartbeats 0

def spineD (n:Nat) (g:Fin 3) (v:Nat):State n := fun i=>
  if g=0 then (if i.val=0∨i.val=1∨i.val=v then 1 else 0)
  else if i.val=0∨i.val=v then 2
  else if i.val=v+1 then (if g=1 then 3 else 2)
  else if i.val=v+2∧g=2 then 1 else 0

def spineRange (n:Nat) (g:Fin 3) (v:Nat):Prop :=
  3≤v∧(if g=0 then v≤n-1 else v≤n-3)

def spineColor (g:Fin 3) (v:Nat):Fin 4 :=
  if g=0 then (if v%3=0 then 2 else if v%3=1 then 1 else 0)
  else if g=1 then (if v%3=0 then 2 else 0)
  else if v%3=2 then 3 else 1

def profile {n:Nat} (s:State n) (a:Fin 4):Nat:=(Finset.univ.filter (fun i=>s i=a)).card

theorem profile_rotate {n:Nat} (s:State n) (r:Nat) (a:Fin 4):profile ((R n^r) s) a=profile s a:=by
  classical
  unfold profile
  let k:Fin (n+1):=⟨r%(n+1),Nat.mod_lt _ (by omega)⟩
  apply Finset.card_bij (fun i _=>i+k)
  · intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,R_fin_index] at hi ⊢
    exact hi
  · intro i hi j hj E
    exact add_right_cancel E
  · intro j hj
    refine ⟨j-k,?_,by abel⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,R_fin_index] at hj ⊢
    change s (j-k+k)=a
    simpa using hj

theorem profile_delta_same {n:Nat} (hn:0<n) {s t:State n} (H:(F n).SameCycle s t) (a:Fin 4):
    profile (delta s) a=profile (delta t) a := by
  obtain ⟨r,hr⟩:=H.exists_nat_pow_eq
  rw [←hr,delta_rotate hn,profile_rotate]

theorem binary_delta2_only {n:Nat} {s:State n} (H:BinaryRep s) (i:Fin (n+1)) (hi:i≠0) :
    delta s i≠2 := by
  unfold delta
  have I:i.val≠0:=fun E=>hi (Fin.ext E)
  rw [dif_neg I]
  rcases H.1 ⟨i.val-1,by have hi:=i.isLt;omega⟩ with A|A <;>
    rcases H.1 i with B|B <;> rw [A,B] <;> decide

theorem binary_delta0 {n:Nat} {s:State n} (H:BinaryRep s):delta s 0=2∨delta s 0=3 := by
  unfold delta
  simp only [Fin.val_zero,dif_pos rfl,H.2.1]
  rcases H.1 0 with A|A <;> rw [A] <;> decide

theorem binary_profile2_le {n:Nat} {s:State n} (H:BinaryRep s):profile (delta s) 2≤1 := by
  classical
  unfold profile
  have S:(Finset.univ.filter (fun i=>delta s i=2))⊆({0}:Finset (Fin (n+1))) := by
    intro i hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi
    simp only [Finset.mem_singleton]
    by_contra I
    exact binary_delta2_only H i I hi
  exact (Finset.card_le_card S).trans (by simp)

theorem profile_of_all {n:Nat} {s:State n} {a:Fin 4} (H:∀ i,s i≠a):profile s a=0:=by
  unfold profile
  have E:Finset.univ.filter (fun i=>s i=a)=∅:=by
    ext i;simp [H i]
  rw [E,Finset.card_empty]

theorem profile_nonzero_of_exists {n:Nat} {s:State n} {a:Fin 4} (H:∃ i,s i=a):0<profile s a:=by
  obtain ⟨i,hi⟩:=H
  apply Finset.card_pos.mpr
  exact ⟨i,by simp [hi]⟩

theorem spineA_values {n v:Nat} (i:Fin (n+1)) : spineD n 0 v i=0∨spineD n 0 v i=1 := by
  unfold spineD
  rw [if_pos (show (0:Fin 3)=0 from rfl)]
  split <;> decide

theorem spine_two_twos {n v:Nat} {g:Fin 3} (hg:g≠0) (H:spineRange n g v):
    2≤profile (spineD n g v) 2 := by
  classical
  have hv:3≤v:=H.1
  have hvN:v<n+1:=by have J:=H.2;rw [if_neg hg] at J;omega
  let j:Fin (n+1):=⟨v,hvN⟩
  have hne:(0:Fin (n+1))≠j:=by intro E;have K:=congrArg Fin.val E;change 0=v at K;omega
  have E:({0,j}:Finset (Fin (n+1)))⊆Finset.univ.filter (fun i=>spineD n g v i=2):=by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with E|E
    · subst i;simp [spineD,hg]
    · subst i;simp [spineD,hg,j]
  have K:=Finset.card_le_card E
  simpa [profile,hne] using K

theorem spine_not_binary {n v:Nat} (hn:8≤n) (g:Fin 3) (H:spineRange n g v)
    {s t:State n} (hs:delta s=spineD n g v) (hst:(F n).SameCycle s t) : ¬BinaryRep t := by
  intro ht
  by_cases hg:g=0
  · subst g
    have p2:profile (delta s) 2=0:=by
      rw [hs]
      apply profile_of_all
      intro i
      rcases spineA_values (v:=v) i with E|E <;> rw [E] <;> decide
    have p3:profile (delta s) 3=0:=by
      rw [hs]
      apply profile_of_all
      intro i
      rcases spineA_values (v:=v) i with E|E <;> rw [E] <;> decide
    rw [profile_delta_same (by omega) hst] at p2 p3
    rcases binary_delta0 ht with E|E
    · have J:=profile_nonzero_of_exists ⟨0,E⟩;omega
    · have J:=profile_nonzero_of_exists ⟨0,E⟩;omega
  · have J:=spine_two_twos hg H
    rw [←hs,profile_delta_same (by omega) hst] at J
    have K:=binary_profile2_le ht
    omega

-- The ordered pair at a right marker, and its context, are invariant
-- under cyclic rotation of the difference word.
theorem marker_pair {n:Nat} (hn:0<n) {s:State n} {j:Fin (n+1)} (H:Mark s j):
    (delta s j=2∧delta s (j+1)=2)∨
    (delta s j=2∧delta s (j+1)=1)∨
    (delta s j=3∧delta s (j+1)=2)∨
    (delta s j=3∧delta s (j+1)=1) := by
  have Hj:j.val<n:=by
    have V:=j.isLt
    by_contra! Hn
    exact marker_last_ne H (Fin.ext (by simp;omega))
  have F:j+1≠0:=by
    intro E
    have V:=congrArg Fin.val E
    simp [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (show 1<n+1 by omega),Nat.mod_eq_of_lt (show j.val+1<n+1 by omega)] at V
  have P:=QuaternaryConnectivity.minus_ne_self hn j
  have Q:=succ_ne hn j
  have E:=H.2.2.2 (j-1) P
  have K:=H.2.2.2 (j+1) Q
  rw [delta_cyclic hn,delta_cyclic hn,if_neg H.1,if_neg F,sub_zero,sub_zero,add_sub_cancel_right,H.2.2.1] -- adjusted below
  rcases E with A|A <;> rcases K with B|B <;> rw [A,B] <;> decide

end QuaternaryPattern
#print axioms QuaternaryPattern.spine_not_binary
#print axioms QuaternaryPattern.marker_pair
