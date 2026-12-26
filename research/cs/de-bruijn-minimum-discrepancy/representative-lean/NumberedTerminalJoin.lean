import GenericAssembly
import Mathlib.Tactic
namespace NumberedTerminalJoin
open Equiv Equiv.Perm GenericRegister GenericReservoirStar GenericReservoirJoin
  GenericAssembly BinaryGreedy
set_option maxHeartbeats 0

def part {A:Type} [DecidableEq A] (S:Finset A) (id:A→Nat) (j:Nat) :=
  S.filter (fun s=>id s=j)
def prefParts {A:Type} [DecidableEq A] (S:Finset A) (id:A→Nat) (j:Nat) :=
  S.filter (fun s=>id s<j)

theorem prefix_one {A:Type} [DecidableEq A] (S:Finset A) (id:A→Nat) :
    prefParts S id 1=part S id 0:=by
  ext x;simp [prefParts,part]

theorem prefix_succ {A:Type} [DecidableEq A] (S:Finset A) (id:A→Nat) (j:Nat) :
    prefParts S id (j+1)=prefParts S id j∪part S id j:=by
  ext x;by_cases h:x∈S <;> simp [prefParts,part,h] <;> omega

theorem prefix_disjoint {A:Type} [DecidableEq A] (S:Finset A) (id:A→Nat) (j:Nat) :
    Disjoint (prefParts S id j) (part S id j):=by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp [prefParts,part] at hx hy;omega

/-- A rooted contact tree can be checked in a completely parallel form:
each numbered part is a cycle under the initial permutation, and each
non-root has one compatible contact to a smaller-numbered part. All
reservoir colors are fixed in advance. No intermediate permutations need
be evaluated, and contacts may reuse endpoints. -/
theorem numbered_join {n k:Nat} {S:Finset (State n k)}
    (id:State n k→Nat) (M:Nat) (hm:0<M) (p0:Perm (State n k)) (z:Buffer n k)
    (hid:∀ x∈S,id x<M)
    (hcycle:∀ j<M,p0.IsCycleOn (part S id j:Set (State n k)))
    (hvalid:∀ s∈S,Valid p0 z s)
    (hparent:∀ j,0<j→j<M→∃ x y,
      x∈prefParts S id j ∧ y∈part S id j ∧
      (∀ i,i≠0→x i=y i) ∧
      (∀ a,z y a=z x a+token a (head x+1)-token a (head y+1))):
    ∃ p:Perm (State n k),p.IsCycleOn (S:Set (State n k)) ∧
      (∀ s∈S,Valid p z s) ∧ (∀ x,x∉S→p x=p0 x):=by
  classical
  have H : ∀ j, j<M → ∃ p:Perm (State n k),
      p.IsCycleOn (prefParts S id (j+1):Set (State n k)) ∧
      (∀ s∈S,Valid p z s) ∧ (∀ x,x∉prefParts S id (j+1)→p x=p0 x) := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨p0,by rw [prefix_one];exact hcycle 0 hm,hvalid,fun _ _=>rfl⟩
    | succ j ih =>
      obtain ⟨p,hp,hv,hout⟩:=ih (by omega)
      obtain ⟨x,y,hx,hy,htail,htransfer⟩:=hparent (j+1) (by omega) hj
      have dis:=prefix_disjoint S id (j+1)
      have hT:p.IsCycleOn (part S id (j+1):Set (State n k)) :=
        agrees_cycle (hcycle (j+1) hj) (fun s hs=>hout s (fun H=>Finset.disjoint_left.mp dis H hs))
      have hxS:x∈S:=(Finset.mem_filter.mp hx).1
      have hyS:y∈S:=(Finset.mem_filter.mp hy).1
      have hxy:x≠y:=fun E=>Finset.disjoint_left.mp dis hx (E ▸ hy)
      refine ⟨p*swap x y,?_,join_valid hxS hyS hxy hv htail htransfer,?_⟩
      · rw [prefix_succ]
        exact BinaryJoin.join hp hT dis hx hy
      · intro w hw
        rw [prefix_succ] at hw
        have Hx:w≠x:=fun E=>hw (E ▸ Finset.mem_union_left _ hx)
        have Hy:w≠y:=fun E=>hw (E ▸ Finset.mem_union_right _ hy)
        rw [mul_apply,swap_apply_of_ne_of_ne Hx Hy]
        exact hout w (fun H=>hw (Finset.mem_union_left _ H))
  obtain ⟨p,hp,hv,hout⟩:=H (M-1) (by omega)
  have E:prefParts S id (M-1+1)=S:=by
    ext x;rw [show M-1+1=M by omega];simp [prefParts]
    exact hid x
  rw [E] at hp hout
  exact ⟨p,hp,hv,hout⟩

theorem numbered_terminal {n k:Nat} {Safe:State n k→(Fin (k+1)→Int)→Prop}
    {S:Finset (State n k)}
    (id:State n k→Nat) (M:Nat) (hm:0<M) (p0:Perm (State n k)) (z:Buffer n k)
    (hid:∀ x∈S,id x<M)
    (hcycle:∀ j<M,p0.IsCycleOn (part S id j:Set (State n k)))
    (hvalid:∀ s∈S,Valid p0 z s)
    (hparent:∀ j,0<j→j<M→∃ x y,
      x∈prefParts S id j ∧ y∈part S id j ∧
      (∀ i,i≠0→x i=y i) ∧
      (∀ a,z y a=z x a+token a (head x+1)-token a (head y+1)))
    (stable:∀ x,F n k x∈S↔x∈S)
    (outside:∀ x,x∉S→p0 x=F n k x)
    (safe:∀ x∈S,Safe x (z x))
    (forced:∀ x,¬GenericFree.Free x→x∈S)
    (seed:∃ x∈S,GenericFree.Free x)
    (boundary:∀ x y,x∈S→¬Flexible z x→GenericTerminal.Edge x y→y∈S) :
    ∃ p,Inv Safe S p z:=by
  obtain ⟨p,hc,hv,ho⟩:=numbered_join id M hm p0 z hid hcycle hvalid hparent
  exact ⟨p,⟨stable,hc,fun x hx=>(ho x hx).trans (outside x hx),hv,safe,forced,seed,boundary⟩⟩
end NumberedTerminalJoin
#print axioms NumberedTerminalJoin.numbered_terminal
