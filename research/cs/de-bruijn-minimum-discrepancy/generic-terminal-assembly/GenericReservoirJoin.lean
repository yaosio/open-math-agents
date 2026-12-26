import GenericTerminal
import ReservoirTransfer
import BinaryJoin
import Mathlib.Tactic
namespace GenericReservoirJoin
open Equiv Equiv.Perm GenericRegister GenericReservoirStar

def Valid {n k:Nat} (p:Perm (State n k)) (z:State n k→Fin (k+1)→Int)
    (s:State n k):Prop:=
  ∃ c:Fin (k+1),p s=append s c ∧
    ∀ a,z (p s) a=z s a+token a (head s+1)-token a c

theorem append_eq {n k:Nat} {s t:State n k}
    (h:∀ i:Fin (n+1),i≠0→s i=t i) (c:Fin (k+1)):
    append s c=append t c:=by
  unfold append
  congr 1
  funext i
  exact h i.succ (Fin.succ_ne_zero i)

/-- Equal-tail successor swaps preserve the reservoir recurrence
    even after previous swaps. This generic lemma is the sound
    primitive underlying successive orbit joins. -/
theorem join_valid {n k:Nat} {p:Perm (State n k)} {z:State n k→Fin (k+1)→Int}
    {S:Finset (State n k)} {x y:State n k}
    (hx:x∈S) (hy:y∈S) (hxy:x≠y)
    (hvalid:∀ s∈S,Valid p z s)
    (htail:∀ i,i≠0→x i=y i)
    (htransfer:∀ a,z y a=z x a+token a (head x+1)-token a (head y+1)):
    ∀ s∈S,Valid (p*swap x y) z s:=by
  intro s hs
  obtain ⟨c,hc,Hc⟩:=hvalid x hx
  obtain ⟨d,hd,Hd⟩:=hvalid y hy
  by_cases Hx:s=x
  · subst s
    refine ⟨d,?_,?_⟩
    · simp [mul_apply,hd,append_eq htail d]
    · intro a
      simp only [mul_apply,swap_apply_left]
      rw [Hd a,htransfer a]
      ring
  · by_cases Hy:s=y
    · subst s
      refine ⟨c,?_,?_⟩
      · simp [mul_apply,hc,append_eq htail c]
      · intro a
        simp only [mul_apply,swap_apply_right]
        rw [Hc a,htransfer a]
        ring
    · obtain ⟨a,ha,H⟩:=hvalid s hs
      exact ⟨a,by simpa [mul_apply,swap_apply_of_ne_of_ne Hx Hy] using ha,
        by simpa [mul_apply,swap_apply_of_ne_of_ne Hx Hy] using H⟩

theorem join_cycle_valid {n k:Nat} {p:Perm (State n k)} {z:State n k→Fin (k+1)→Int}
    {S T:Finset (State n k)} {x y:State n k}
    (hS:p.IsCycleOn (S:Set (State n k))) (hT:p.IsCycleOn (T:Set (State n k)))
    (dis:Disjoint S T) (hx:x∈S) (hy:y∈T)
    (hvalid:∀ s∈S∪T,Valid p z s)
    (htail:∀ i,i≠0→x i=y i)
    (htransfer:∀ a,z y a=z x a+token a (head x+1)-token a (head y+1)):
    (p*swap x y).IsCycleOn (↑(S∪T):Set (State n k)) ∧
      ∀ s∈S∪T,Valid (p*swap x y) z s:=by
  have hxy:x≠y:=fun E=>Finset.disjoint_left.mp dis hx (E ▸ hy)
  exact ⟨BinaryJoin.join hS hT dis hx hy,
    join_valid (Finset.mem_union_left T hx) (Finset.mem_union_right S hy) hxy hvalid htail htransfer⟩
end GenericReservoirJoin
#print axioms GenericReservoirJoin.join_cycle_valid
