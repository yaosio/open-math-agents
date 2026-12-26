import FiveDelta
import Mathlib.Tactic
namespace FiveOrbitKey
open Equiv Equiv.Perm FiveRegister FiveDelta

theorem rotate_mod {n:Nat} (d:State n) (r:Nat):
    (R n^r) d=(R n^(r%(n+1))) d:=by
  funext i
  rw [R_fin_index,R_fin_index]
  congr 1
  apply Fin.ext
  simp [Nat.mod_mod]

/-- Two increment-register states are in the same orbit iff their
    circular difference words agree after at most one length of
    rotations. This justifies canonical necklace keys and avoids
    enumerating the full five-times-length orbit. -/
theorem bounded_delta_iff {n:Nat} (hn:0<n) (s t:State n):
    (F n).SameCycle s t ↔ ∃ r<n+1,delta t=(R n^r) (delta s):=by
  constructor
  · intro H
    obtain ⟨j,hj⟩:=H.exists_nat_pow_eq
    refine ⟨j%(n+1),Nat.mod_lt _ (by omega),?_⟩
    rw [←hj,delta_rotate hn,rotate_mod]
  · rintro ⟨r,hr,H⟩
    exact same_of_delta hn H
end FiveOrbitKey
#print axioms FiveOrbitKey.bounded_delta_iff
