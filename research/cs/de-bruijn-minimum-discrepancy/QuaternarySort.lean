import QuaternaryMarkerUnique
import QuaternaryEditReach
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace QuaternarySort
open Equiv Equiv.Perm QuaternaryRegister QuaternaryForced QuaternaryGreedy QuaternaryExtension QuaternaryMarker QuaternaryMarkerUnique QuaternaryEditReach
open scoped BigOperators
set_option maxHeartbeats 0

def weight {n:Nat} (s:State n) : ℕ := ∑ i:Fin (n+1),(s i).val

def energy {n:Nat} (s:State n) : ℕ := ∑ i:Fin (n+1), i.val*(s i).val

def sortedWord (n w:Nat):State n := fun i=>if i.val<w then 1 else 0

def Adj {n:Nat} (s:State n) (i:Fin (n+1)) : Prop :=
  ∃ h:i.val<n, s i=0 ∧ s ⟨i.val+1,by omega⟩=1

theorem Adj.lt {n:Nat} {s:State n} {i:Fin (n+1)} (A:Adj s i):i.val<n:=A.choose
theorem Adj.zero {n:Nat} {s:State n} {i:Fin (n+1)} (A:Adj s i):s i=0:=A.choose_spec.1
theorem Adj.one {n:Nat} {s:State n} {i:Fin (n+1)} (A:Adj s i):s ⟨i.val+1,by have H:=A.lt;omega⟩=1:=A.choose_spec.2

def swap01 {n:Nat} (s:State n) (i:Fin (n+1)) : State n :=
  fun j=>if j=i then 1 else if j.val=i.val+1 then 0 else s j

theorem monotone_binary {n:Nat} {s:State n} (h:BinaryRep s) (H:∀ i,¬Adj s i) :
    ∀ (i j:Fin (n+1)),i.val≤j.val → s i=0 → s j=0 := by
  intro i j hij h0
  have aux:∀ (k:Nat)(hk:i.val+k<n+1),s ⟨i.val+k,hk⟩=0:=by
    intro k
    induction k with
    | zero => intro hk;simpa using h0
    | succ k ih =>
      intro hk
      let a:Fin (n+1):=⟨i.val+k,by omega⟩
      have E:s a=0:=ih (by omega)
      rcases h.1 ⟨i.val+k+1,hk⟩ with V|V
      · exact V
      · exact False.elim (H a ⟨by change i.val+k<n;omega,E,by simpa [a,Nat.add_assoc] using V⟩)
  have E:=aux (j.val-i.val) (by have h:=j.isLt;omega)
  have J:(⟨i.val+(j.val-i.val),by have h:=j.isLt;omega⟩:Fin (n+1))=j:=by apply Fin.ext;simp;omega
  rwa [J] at E

theorem sorted_of_no_adj {n:Nat} {s:State n} (h:BinaryRep s) (H:∀ i,¬Adj s i) :
    ∃ w,0<w∧w≤n∧s=sortedWord n w := by
  classical
  let w:Nat:=Nat.find (show ∃ k,∃ hk:k<n+1,s ⟨k,hk⟩=0 from ⟨n,by omega,h.2.1⟩)
  have hw:=Nat.find_spec (show ∃ k,∃ hk:k<n+1,s ⟨k,hk⟩=0 from ⟨n,by omega,h.2.1⟩)
  obtain ⟨hwN,hw0⟩:=hw
  have hw1:w>0:=by
    by_contra! H0
    obtain ⟨i,hi⟩:=h.2.2
    have Z:=monotone_binary h H ⟨w,hwN⟩ i (by change w ≤ i.val;omega) hw0
    rw [hi] at Z
    contradiction
  refine ⟨w,hw1,by omega,?_⟩
  funext i
  unfold sortedWord
  by_cases I:i.val<w
  · rw [if_pos I]
    rcases h.1 i with E|E
    · have C:w ≤ i.val:=Nat.find_min' _ ⟨i.isLt,E⟩
      exact False.elim (by omega)
    · exact E
  · rw [if_neg I]
    exact monotone_binary h H ⟨w,hwN⟩ i (by change w ≤ i.val;omega) hw0

theorem swap_rep {n:Nat} {s:State n} {i:Fin (n+1)} (h:BinaryRep s) (A:Adj s i) :
    BinaryRep (swap01 s i) := by
  have H:i.val+1<n:=by
    have Hn:=A.lt
    by_contra! H
    have J:(⟨i.val+1,by omega⟩:Fin (n+1))=Fin.last n:=Fin.ext (by simp;omega)
    have K:=A.one
    rw [J,h.2.1] at K
    contradiction
  refine ⟨?_,?_,⟨i,by simp [swap01]⟩⟩
  · intro j
    unfold swap01
    split
    · exact Or.inr rfl
    · split
      · exact Or.inl rfl
      · exact h.1 j
  · have E:Fin.last n≠i:=by intro J;have K:=congrArg Fin.val J;simp at K;omega
    simp [swap01,E,show n≠i.val+1 by omega,h.2.1]

theorem sum_two_split {n:Nat} (f:Fin (n+1)→Nat) (i j:Fin (n+1)) (hne:i≠j) :
    ∑ k,f k = f i+f j+∑ k∈(Finset.univ.erase i).erase j,f k := by
  classical
  have hI:i∈(Finset.univ:Finset (Fin (n+1))):=Finset.mem_univ _
  have hJ:j∈(Finset.univ.erase i:Finset (Fin (n+1))):=by simp [hne.symm]
  have E:=Finset.sum_erase_add (s:=Finset.univ) f hI
  have F:=Finset.sum_erase_add (s:=Finset.univ.erase i) f hJ
  omega

theorem swap_energy {n:Nat} {s:State n} {i:Fin (n+1)} (A:Adj s i) :
    energy (swap01 s i)+1=energy s := by
  classical
  let j:Fin (n+1):=⟨i.val+1,by have H:=A.lt;omega⟩
  have hne:i≠j:=by intro J;have E:=congrArg Fin.val J;change i.val=i.val+1 at E;omega
  have H1:swap01 s i i=1:=by simp [swap01]
  have H2:swap01 s i j=0:=by simp [swap01,hne.symm,j]
  have h1:s i=0:=A.zero
  have h2:s j=1:=A.one
  unfold energy
  rw [sum_two_split _ i j hne,sum_two_split (fun i=>i.val*(s i).val) i j hne]
  simp only [H1,H2,h1,h2,Fin.val_zero,Fin.val_one,Nat.mul_zero,Nat.mul_one]
  have E:(∑ k∈(Finset.univ.erase i).erase j,k.val*(swap01 s i k).val)=
      ∑ k∈(Finset.univ.erase i).erase j,k.val*(s k).val:=by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hk
    have H:k.val≠i.val+1:=by intro h;exact hk.1 (Fin.ext h)
    simp [swap01,hk.2,H]
  rw [E]
  change i.val+0+_+1=0+(i.val+1)+_
  omega

theorem normalization {n:Nat} (P:State n→Prop)
    (base:∀ w,0<w→w≤n→P (sortedWord n w))
    (step:∀ s,BinaryRep s→ (∃ i,Adj s i)→ P s ∨ ∃ i,Adj s i ∧ (P (swap01 s i)→P s))
    (s:State n) (h:BinaryRep s) : P s := by
  classical
  induction M:energy s using Nat.strong_induction_on generalizing s with
  | h M ih =>
    by_cases A:∃ i,Adj s i
    · rcases step s h A with H|⟨i,hi,H⟩
      · exact H
      · apply H
        have E:=swap_energy hi
        exact ih (energy (swap01 s i)) (by omega) _ (swap_rep h hi) rfl
    · obtain ⟨w,hw,hN,E⟩:=sorted_of_no_adj h (by simpa using A)
      rw [E]
      exact base w hw hN

end QuaternarySort
#print axioms QuaternarySort.normalization
