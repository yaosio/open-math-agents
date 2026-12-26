import FiveCorridorFamily
import Mathlib.Tactic
namespace FiveCorridorDistinct
open FiveCorridorPattern FiveCorridorBridge FiveCorridorFamily FiveRegister FiveDelta Equiv Equiv.Perm
set_option maxHeartbeats 0

def nz (l:L):Nat:=(l.filter (fun a=>a≠0)).length
theorem nz_app (a b:L):nz (a++b)=nz a+nz b:=by simp [nz]
theorem nz_Z (r:Nat):nz (Z r)=0:=by simp [nz,Z]
def P (r:Nat) (i:Fin 5):L:=![p₀ r,p₁ r,p₂ r,p₃ r,p₄ r] i
theorem P_mem (r:Nat) (i:Fin 5):P r i∈[p₀ r,p₁ r,p₂ r,p₃ r,p₄ r]:=by
  fin_cases i <;> simp [P]
theorem nz_P (r:Nat) (i:Fin 5):nz (P r i)=3+2*i.val:=by
  have A0:nz (A r)=1:=by unfold A B;rw [nz_app,nz_app,nz_Z];rfl
  have B0:nz (B r)=1:=by unfold B;rw [nz_app,nz_Z];rfl
  have C0:nz (C r)=3:=by unfold C;rw [nz_app,B0];rfl
  have D0:nz (D r)=3:=by unfold D;rw [nz_app,nz_Z];rfl
  have E0:nz (E r)=5:=by unfold E;rw [nz_app,D0];rfl
  fin_cases i
  · change nz (p₀ r)=3;unfold p₀;simp only [nz_app,A0,B0,B0] <;> decide
  · change nz (p₁ r)=5;unfold p₁;simp only [nz_app,C0,B0,B0] <;> decide
  · change nz (p₂ r)=7;unfold p₂;simp only [nz_app,C0,D0,B0] <;> decide
  · change nz (p₃ r)=9;unfold p₃;simp only [nz_app,C0,D0,D0] <;> decide
  · change nz (p₄ r)=11;unfold p₄;simp only [nz_app,E0,D0,D0] <;> decide

theorem nz_cycle {n:Nat} (hn:0<n) {s t:State n} (h:(F n).SameCycle s t):
    nz (List.ofFn (delta s))=nz (List.ofFn (delta t)):=by
  obtain ⟨j,H⟩:=h.exists_nat_pow_eq
  rw [←H,delta_rotate hn,rotated_pow]
  unfold nz
  have E:=List.rotate_perm (List.ofFn (delta s)) j
  exact (E.filter _).length_eq.symm

theorem distinct (r:Nat) (i j:Fin 5) (h:i≠j):
    ¬(F (3*r+10)).SameCycle (S r (P r i)) (S r (P r j)):=by
  intro H
  have E:=nz_cycle (by omega) H
  rw [delta_S _ _ (P_mem r i),delta_S _ _ (P_mem r j),nz_P,nz_P] at E
  exact h (Fin.ext (by omega))
end FiveCorridorDistinct
#print axioms FiveCorridorDistinct.distinct
