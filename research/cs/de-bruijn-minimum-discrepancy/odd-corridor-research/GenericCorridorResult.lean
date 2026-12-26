import GenericCorridorFree
import Mathlib.Tactic
namespace GenericCorridorResult
open GenericCorridorPattern GenericCorridorShape GenericCorridorArithmetic
  GenericCorridorBridge GenericCorridorFree GenericRegister GenericDelta
  GenericVoltageCorridor GenericFree Equiv Equiv.Perm
set_option maxHeartbeats 0
variable {K:Nat}
variable {a:Fin (K+1)}

theorem inverse_two (hk:4≤K) (he:K%2=0):
    ∃ a:Fin (K+1),a+a=1:=by
  let a:Fin (K+1):=⟨K/2+1,by omega⟩
  refine ⟨a,?_⟩
  apply Fin.ext
  rw [Fin.val_add]
  change ((K/2+1)+(K/2+1))%(K+1)=1%(K+1)
  rw [show (K/2+1)+(K/2+1)=1+(K+1) by omega,Nat.add_mod_right]

theorem a_ne_zero (hk:4≤K) (a:Fin (K+1)) (ha:a+a=1):a≠0:=by
  intro E
  rw [E,zero_add] at ha
  have H:=congrArg Fin.val ha
  change 0=1%(K+1) at H
  rw [Nat.mod_eq_of_lt (by omega:1<K+1)] at H
  omega

def S (a:Fin (K+1)) (r i:Nat):State ((K-1)*(r+3)+1) K :=
  fromList (pat a r (K-1) i)

theorem delta_S (hk:4≤K) (ha:a+a=1) (r i:Nat):
    List.ofFn (delta (S a r i))=pat a r (K-1) i:=by
  apply delta_from
  · rw [pat_len _ _ _ _ (by omega)]
  · rw [pat_sum _ _ _ _ (by omega),penult_smul (by omega) _ ha]

theorem all_contacts (hk:4≤K) (ha:a+a=1) (r i:Nat) (hi:i<K):
    Voltage (S a r i) (S a r (i+1)) a ∧ Voltage (S a r i) (S a r (i+1)) (-a):=by
  have H:=all_edges a r (K-1) i (by omega) (by omega)
  constructor <;> apply voltage_of_lists (by omega)
  · rw [delta_S hk ha,pat_sum _ _ _ _ (by omega),penult_smul (by omega) _ ha]
  · rw [delta_S hk ha,delta_S hk ha];exact H.1
  · rw [delta_S hk ha,pat_sum _ _ _ _ (by omega),penult_smul (by omega) _ ha]
  · rw [delta_S hk ha,delta_S hk ha];exact H.2

theorem nz_cycle {n:Nat} (hn:0<n) {s t:State n K} (h:(F n K).SameCycle s t):
    nz (List.ofFn (delta s))=nz (List.ofFn (delta t)):=by
  obtain ⟨j,H⟩:=h.exists_nat_pow_eq
  rw [←H,delta_rotate hn,rotated_pow]
  unfold nz
  have E:=List.rotate_perm (List.ofFn (delta s)) j
  exact (E.filter _).length_eq.symm

theorem distinct (hk:4≤K) (ha:a+a=1) (r i j:Nat) (hi:i≤K) (hj:j≤K) (h:i≠j):
    ¬(F ((K-1)*(r+3)+1) K).SameCycle (S a r i) (S a r j):=by
  intro H
  have E:=nz_cycle (by omega) H
  rw [delta_S hk ha,delta_S hk ha,pat_nz _ (a_ne_zero hk a ha) _ _ _ (by omega) (by omega),
    pat_nz _ (a_ne_zero hk a ha) _ _ _ (by omega) (by omega)] at E
  omega

/-- For every odd alphabet Q=K+1>=5 and each order
N=(Q-2)*(r+3)+2, a connected chain of Q pairwise distinct free
orbits can reconcile arbitrary endpoint star depths. -/
theorem corridor_exists (hk:4≤K) (he:K%2=0) (r:Nat):
    ∃ s:Nat→State ((K-1)*(r+3)+1) K,
      (∀ i≤K,Free (s i))∧
      (∀ i j,i≤K→j≤K→i≠j→¬(F ((K-1)*(r+3)+1) K).SameCycle (s i) (s j))∧
      (∀ anchor d₀ dK:Fin (K+1),∃ depths:Nat→Fin (K+1),depths 0=d₀∧depths K=dK∧
        ∀i<K,Compatible anchor (depths i) (depths (i+1)) (s i) (s (i+1))):=by
  obtain ⟨a,ha⟩:=inverse_two hk he
  refine ⟨S a r,?_,?_,?_⟩
  · intro i hi;exact pat_free a ha hk r i
  · intro i j hi hj H;exact distinct hk ha r i j hi hj H
  · intro anchor d₀ dK
    exact corridor (S a r) a anchor d₀ dK ha (fun i hi=>all_contacts hk ha r i hi)
end GenericCorridorResult
#print axioms GenericCorridorResult.corridor_exists
