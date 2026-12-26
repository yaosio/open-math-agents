import FiniteBalance
import Mathlib.Data.Fintype.Basic
namespace ChunkedFinite
open N2Block FiniteBalance

inductive Data where
  | leaf (bits:Nat)
  | node (split:Nat) (left right:Data)

def chunk : Data → Nat → Nat
  | .leaf bits, _ => bits
  | .node d a b, i => if i < d then chunk a i else chunk b (i-d)

def digit (data : Data) (width i : Nat) : Nat :=
  (chunk data (i/64) / 2^(width*(i%64))) % 2^width

def letter (d:Data) (N : Nat) (i : Nat) : Fin 4 :=
  ⟨digit d 2 (i%N), by exact Nat.mod_lt _ (by decide)⟩

def code (d:Data) (N : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => (letter d N i).val + 4 * code d N n (i+1)

theorem code_congr {d:Data} {N n i j:Nat}
  (h:∀ t<n,letter d N (i+t)=letter d N (j+t)) :
  code d N n i=code d N n j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [code,code,show letter d N i=letter d N j from by simpa using h 0 (by omega)]
    rw [ih (i:=i+1) (j:=j+1)]
    intro t ht
    simpa [Nat.add_assoc, Nat.add_comm 1 t] using h (1+t) (by omega)

def p (pd:Data) (N width i:Nat) (a:Fin 4):Int :=
  Int.ofNat (digit pd width ((i%N)*4+a.val))

def lower (ld:Data) (width:Nat) (a b:Fin 4):Int :=
  Int.ofNat (digit ld width (a.val*4+b.val)) - Int.ofNat (2^(width-1))

def ok (n N:Nat) (w inv pd ld:Data) (width i:Nat) : Prop :=
  digit inv (2*n) (code w N n i)=i ∧
  (∀ a:Fin 4, p pd N width (i+1) a-p pd N width i a =
      (if letter w N i=a then 1 else 0) - (if letter w N i=0 then 1 else 0)) ∧
  (∀ a b:Fin 4, lower ld width a b≤p pd N width i a-p pd N width i b ∧
    p pd N width i a-p pd N width i b≤lower ld width a b+n)

instance (n N:Nat) (w inv pd ld:Data) (width i:Nat) : Decidable (ok n N w inv pd ld width i) := by
  unfold ok
  infer_instance

theorem result {w inv pd ld:Data} {n width:Nat}
  (h:∀ i:Fin (4^n),ok n (4^n) w inv pd ld width i.val):
  ∃ f:Nat→Fin 4,IsDeBruijn n 4 f ∧ ∀ s L a b, L≤4^n → occ f a s L≤occ f b s L+n := by
  have hN:0<4^n:=by exact Nat.pow_pos (by decide)
  refine ⟨letter w (4^n),⟨?_,?_⟩,?_⟩
  · intro i
    unfold letter
    simp [Nat.add_mod_right]
  · intro i j hi hj H
    have E:=code_congr H
    have A:digit inv (2*n) (code w (4^n) n i)=i:=(h ⟨i,hi⟩).1
    have B:digit inv (2*n) (code w (4^n) n j)=j:=(h ⟨j,hj⟩).1
    rw [E,B] at A
    exact A.symm
  · have aux:∀ i,ok n (4^n) w inv pd ld width (i%4^n) := fun i=>h ⟨i%4^n,Nat.mod_lt _ hN⟩
    intro s L a b _
    refine bound_of_potential (letter w (4^n)) (p pd (4^n) width) (lower ld width) ?_ ?_ s L a b
    · intro i a b
      have A:=(aux i).2.1 a
      have B:=(aux i).2.1 b
      simp only [p,letter,Nat.mod_mod, Nat.mod_add_mod] at A B
      unfold p letter
      omega
    · intro i a b
      have A:=(aux i).2.2 a b
      simpa only [p,Nat.mod_mod] using A

theorem split {P:Nat→Prop} (s z t:Nat)
    (A:∀ i:Fin z,P (s+i.val)) (B:∀ i:Fin t,P (s+z+i.val)) :
    ∀ i:Fin (z+t), P (s+i.val) := by
  intro i
  by_cases H:i.val<z
  · exact A ⟨i.val,H⟩
  · have hi:=i.isLt
    have C:=B ⟨i.val-z,by omega⟩
    change P (s+z+(i.val-z)) at C
    rwa [show s+z+(i.val-z)=s+i.val by omega] at C
end ChunkedFinite
#print axioms ChunkedFinite.result
