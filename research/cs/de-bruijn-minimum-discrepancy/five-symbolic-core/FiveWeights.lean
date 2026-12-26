import FiveDelta
import Mathlib.Tactic
namespace FiveWeights
open Equiv Equiv.Perm FiveRegister FiveDelta

def A (n w : Nat) : State n := fun i => if i.val < n+1-w then 0 else 3


/-- In the nontrivial range the isolated weight word has exactly two
    nonzero circular differences, both equal to 2. -/
theorem delta_A (n w : Nat) (hw : 0<w) (hwn : w<n+1) (i : Fin (n+1)) :
    delta (A n w) i = if i.val=0 ∨ i.val=n+1-w then 2 else 0 := by
  by_cases h0 : i.val=0
  · have E : i=0 := Fin.ext h0
    subst i
    have hlast : ¬(Fin.last n).val < n+1-w := by simp;omega
    have hz : (0:Fin (n+1)).val < n+1-w := by change 0<n+1-w;omega
    unfold delta
    rw [dif_pos (show (0:Fin (n+1)).val=0 from rfl),if_pos (show (0:Fin (n+1)).val=0 ∨ (0:Fin (n+1)).val=n+1-w from Or.inl rfl)]
    unfold A
    rw [if_neg hlast,if_pos hz]
    decide
  · rw [delta,dif_neg h0]
    have H : (⟨i.val-1,by have hi:=i.isLt;omega⟩:Fin (n+1)).val=i.val-1 := rfl
    change (if i.val-1<n+1-w then (0:Fin 5) else 3) -
      (if i.val<n+1-w then 0 else 3) =
        if i.val=0 ∨ i.val=n+1-w then 2 else 0
    by_cases hc : i.val=n+1-w
    · rw [if_pos (by omega),if_neg (by omega),if_pos (Or.inr hc)]
      decide
    · rw [if_neg (show ¬(i.val=0 ∨ i.val=n+1-w) by tauto)]
      by_cases hl : i.val<n+1-w
      · rw [if_pos (by omega),if_pos hl]
        decide
      · rw [if_neg (by omega),if_neg hl]
        decide

theorem delta_A_ne (n w : Nat) (hw : 0<w) (hwn : w<n+1) (i : Fin (n+1)) :
    delta (A n w) i ≠ 0 ↔ i.val=0 ∨ i.val=n+1-w := by
  rw [delta_A n w hw hwn i]
  split <;> simp_all

/-- Different low-half weights belong to different increment-register
    orbits, including the half-weight boundary. -/
theorem weights_distinct {n w v : Nat} (hw:0<w) (hv:0<v)
    (hw2:2*w≤n+1) (hv2:2*v≤n+1)
    (H:(F n).SameCycle (A n w) (A n v)) : w=v := by
  have hN : 0<n := by omega
  obtain ⟨k,hk⟩ := H.exists_nat_pow_eq
  have E : delta (A n v) = (R n^k) (delta (A n w)) := by
    rw [←hk, delta_rotate hN]
  let q : Fin (n+1) := ⟨k%(n+1),Nat.mod_lt _ (by omega)⟩
  let j : Fin (n+1) := ⟨n+1-v,by omega⟩
  have H0 : delta (A n v) 0 ≠ 0 := (delta_A_ne n v hv (by omega) 0).2 (Or.inl rfl)
  have Hj : delta (A n v) j ≠ 0 := (delta_A_ne n v hv (by omega) j).2 (Or.inr rfl)
  rw [E,R_fin_index] at H0 Hj
  change delta (A n w) (0+q) ≠ 0 at H0
  change delta (A n w) (j+q) ≠ 0 at Hj
  rw [zero_add] at H0
  have H0 := (delta_A_ne n w hw (by omega) q).1 H0
  have Hj := (delta_A_ne n w hw (by omega) (j+q)).1 Hj
  rcases H0 with h0|h0
  · have hq : q=0 := Fin.ext h0
    rw [hq,add_zero] at Hj
    change n+1-v=0 ∨ n+1-v=n+1-w at Hj
    omega
  · have Hne : (j+q).val ≠ n+1-w := by
      intro he
      have eq : j+q=q := Fin.ext (he.trans h0.symm)
      have eq' : j=0 := by exact add_right_cancel (show j+q=0+q by simpa using eq)
      have := congrArg Fin.val eq'
      change n+1-v=0 at this
      omega
    have hz : (j+q).val=0 := Hj.resolve_right Hne
    rw [Fin.val_add] at hz
    change (n+1-v+q.val)%(n+1)=0 at hz
    rw [h0] at hz
    have hsum : n+1 ≤ n+1-v+(n+1-w) := by omega
    rw [Nat.mod_eq_sub_mod hsum, Nat.mod_eq_of_lt (by omega)] at hz
    omega
end FiveWeights
#print axioms FiveWeights.weights_distinct
