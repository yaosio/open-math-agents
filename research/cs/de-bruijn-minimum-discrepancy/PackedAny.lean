import ChunkedFinite
import Mathlib.Data.Fintype.Basic
namespace PackedAny
open N2Block FiniteBalance ChunkedFinite
set_option maxHeartbeats 0

def letter (d:Data) (k N b:Nat) (hk:0<k) (i:Nat):Fin k :=
  ⟨digit d b (i%N)%k,Nat.mod_lt _ hk⟩

def code (d:Data) (k N b:Nat) (hk:0<k):Nat→Nat→Nat
  | 0,_=>0
  | n+1,i=>(letter d k N b hk i).val+k*code d k N b hk n (i+1)

theorem code_congr {d:Data} {k N b n i j:Nat} {hk:0<k}
    (h:∀ t<n,letter d k N b hk (i+t)=letter d k N b hk (j+t)):
    code d k N b hk n i=code d k N b hk n j:=by
  induction n generalizing i j with
  | zero=>rfl
  | succ n ih=>
    rw [code,code,show letter d k N b hk i=letter d k N b hk j from by simpa using h 0 (by omega)]
    rw [ih (i:=i+1) (j:=j+1)]
    intro t ht
    simpa [Nat.add_assoc,Nat.add_comm 1 t] using h (1+t) (by omega)

def p (pd:Data) (k N width i:Nat) (a:Fin k):Int :=
  Int.ofNat (digit pd width ((i%N)*k+a.val))
def lo (ld:Data) (k width:Nat) (a b:Fin k):Int :=
  Int.ofNat (digit ld width (a.val*k+b.val))-Int.ofNat (2^(width-1))

def ok (k n N bw iw pw:Nat) (hk:0<k) (w inv pd ld:Data) (i:Nat):Prop :=
  digit inv iw (code w k N bw hk n i)=i ∧
  (∀ a:Fin k,p pd k N pw (i+1) a-p pd k N pw i a=
    (if letter w k N bw hk i=a then 1 else 0)-(if (letter w k N bw hk i).val=0 then 1 else 0)) ∧
  (∀ a b:Fin k,lo ld k pw a b≤p pd k N pw i a-p pd k N pw i b ∧
    p pd k N pw i a-p pd k N pw i b≤lo ld k pw a b+n)

instance (k n N bw iw pw:Nat) (hk:0<k) (w inv pd ld:Data) (i:Nat):Decidable (ok k n N bw iw pw hk w inv pd ld i):=by
  unfold ok
  infer_instance

theorem result {w inv pd ld:Data} {k n bw iw pw:Nat} (hk:0<k)
    (h:∀ i:Fin (k^n),ok k n (k^n) bw iw pw hk w inv pd ld i.val):
    ∃ f:Nat→Fin k,IsDeBruijn n k f ∧ ∀ s L a b,L ≤ k^n → occ f a s L ≤ occ f b s L + n := by
  have hN:0<k^n:=Nat.pow_pos hk
  refine ⟨letter w k (k^n) bw hk,⟨?_,?_⟩,?_⟩
  · intro i
    unfold letter
    simp [Nat.add_mod_right]
  · intro i j hi hj H
    have E:=code_congr H
    have A:digit inv iw (code w k (k^n) bw hk n i)=i:=(h ⟨i,hi⟩).1
    have B:digit inv iw (code w k (k^n) bw hk n j)=j:=(h ⟨j,hj⟩).1
    rw [E,B] at A
    exact A.symm
  · have aux:∀ i,ok k n (k^n) bw iw pw hk w inv pd ld (i%(k^n)):= fun i=>h ⟨i%(k^n),Nat.mod_lt _ hN⟩
    intro s L a b _
    refine bound_of_potential (letter w k (k^n) bw hk) (p pd k (k^n) pw) (lo ld k pw) ?_ ?_ s L a b
    · intro i a b
      have A:=(aux i).2.1 a
      have B:=(aux i).2.1 b
      simp only [p,letter,Nat.mod_mod,Nat.mod_add_mod] at A B
      unfold p letter
      omega
    · intro i a b
      have A:=(aux i).2.2 a b
      simpa only [p,Nat.mod_mod] using A

end PackedAny
#print axioms PackedAny.result
