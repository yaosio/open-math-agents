import ChunkedFinite
import Mathlib.Tactic.FinCases
namespace ChunkedFast
open ChunkedFinite N2Block FiniteBalance
set_option maxHeartbeats 0

def check (n N:Nat) (w inv pd ld:Data) (width i:Nat) : Bool :=
  let p0:=p pd N width i 0
  let p1:=p pd N width i 1
  let p2:=p pd N width i 2
  let p3:=p pd N width i 3
  let q0:=p pd N width (i+1) 0
  let q1:=p pd N width (i+1) 1
  let q2:=p pd N width (i+1) 2
  let q3:=p pd N width (i+1) 3
  let x:=letter w N i
  let c: Int := if x=0 then 1 else 0
  let test := fun a b v => decide (lower ld width a b ≤ v ∧ v ≤ lower ld width a b+n)
  decide (digit inv (2*n) (code w N n i)=i) &&
  decide (p0=q0) &&
  decide (q1-p1=(if x=1 then 1 else 0)-c) &&
  decide (q2-p2=(if x=2 then 1 else 0)-c) &&
  decide (q3-p3=(if x=3 then 1 else 0)-c) &&
  test 0 1 (p0-p1) && test 0 2 (p0-p2) && test 0 3 (p0-p3) &&
  test 1 2 (p1-p2) && test 1 3 (p1-p3) && test 2 3 (p2-p3)

def lo (ld:Data) (width n:Nat) (a b:Fin 4):Int :=
  if a=b then 0 else if a<b then lower ld width a b else -lower ld width b a-n

theorem check_facts {n N:Nat} {w inv pd ld:Data} {width i:Nat}
    (h:check n N w inv pd ld width i=true):
    digit inv (2*n) (code w N n i)=i ∧
    (∀ a:Fin 4,p pd N width (i+1) a-p pd N width i a=
      (if letter w N i=a then 1 else 0)-(if letter w N i=0 then 1 else 0)) ∧
    (∀ a b:Fin 4,lo ld width n a b≤p pd N width i a-p pd N width i b ∧
      p pd N width i a-p pd N width i b≤lo ld width n a b+n) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hInv,h0⟩,h1⟩,h2⟩,h3⟩,h01⟩,h02⟩,h03⟩,h12⟩,h13⟩,h23⟩
  refine ⟨hInv,?_,?_⟩
  · intro a
    fin_cases a
    · change p pd N width (i+1) 0-p pd N width i 0 = _
      rw [←h0]
      simp
    · exact h1
    · exact h2
    · exact h3
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [lo] at * <;> omega

theorem result {w inv pd ld:Data} {n width:Nat}
  (h:∀ i:Fin (4^n),check n (4^n) w inv pd ld width i.val=true):
  ∃ f:Nat→Fin 4,IsDeBruijn n 4 f ∧ ∀ s L a b, L≤4^n → occ f a s L≤occ f b s L+n := by
  have hN:0<4^n:=by exact Nat.pow_pos (by decide)
  refine ⟨letter w (4^n),⟨?_,?_⟩,?_⟩
  · intro i
    unfold letter
    simp [Nat.add_mod_right]
  · intro i j hi hj H
    have E:=code_congr H
    have A:= (check_facts (h ⟨i,hi⟩)).1
    have B:= (check_facts (h ⟨j,hj⟩)).1
    change digit inv (2*n) (code w (4^n) n i)=i at A
    change digit inv (2*n) (code w (4^n) n j)=j at B
    rw [E,B] at A
    exact A.symm
  · have aux:∀ i, check n (4^n) w inv pd ld width (i%4^n)=true := fun i=>h ⟨i%4^n,Nat.mod_lt _ hN⟩
    intro s L a b _
    refine bound_of_potential (letter w (4^n)) (p pd (4^n) width) (lo ld width n) ?_ ?_ s L a b
    · intro i a b
      have A:=(check_facts (aux i)).2.1 a
      have B:=(check_facts (aux i)).2.1 b
      simp only [p,letter,Nat.mod_mod,Nat.mod_add_mod] at A B
      unfold p letter
      omega
    · intro i a b
      have A:=(check_facts (aux i)).2.2 a b
      simpa only [p,Nat.mod_mod] using A

end ChunkedFast
#print axioms ChunkedFast.result
