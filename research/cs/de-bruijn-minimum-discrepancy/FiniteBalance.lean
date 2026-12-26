import N2Block

namespace FiniteBalance
open N2Block
-- A periodic potential certificate. Unlike checking all intervals, it is
-- enough to check the potential at each residue and its single-step change.
theorem telescope {k:Nat} (w:Nat→Fin k) (p:Nat→Fin k→Int)
    (hstep:∀ (i:Nat) (a b:Fin k),
      p (i+1) a-p (i+1) b-(p i a-p i b)=
        (if w i=a then 1 else 0)-(if w i=b then 1 else 0))
    (s L:Nat) (a b:Fin k) :
    (occ w a s L:Int)-(occ w b s L:Int)=
      p (s+L) a-p (s+L) b-(p s a-p s b) := by
  induction L with
  | zero => simp [occ_zero]
  | succ L ih =>
    rw [occ_succ,occ_succ,show s+(L+1)=s+L+1 by omega]
    have H:=hstep (s+L) a b
    have hA : Int.ofNat (if w (s+L)=a then 1 else 0)=(if w (s+L)=a then 1 else 0) := by split <;> rfl
    have hB : Int.ofNat (if w (s+L)=b then 1 else 0)=(if w (s+L)=b then 1 else 0) := by split <;> rfl
    simp only [Int.natCast_add] 
    simp only [Int.ofNat_eq_coe] at hA hB
    rw [hA,hB]
    omega

theorem bound_of_potential {k n:Nat} (w:Nat→Fin k) (p:Nat→Fin k→Int)
    (lo:Fin k→Fin k→Int)
    (hstep:∀ (i:Nat) (a b:Fin k),
      p (i+1) a-p (i+1) b-(p i a-p i b)=
        (if w i=a then 1 else 0)-(if w i=b then 1 else 0))
    (hbound:∀ i a b,lo a b≤p i a-p i b ∧ p i a-p i b≤lo a b+n) :
    ∀ s L a b,occ w a s L≤occ w b s L+n := by
  intro s L a b
  have h:=telescope w p hstep s L a b
  have h1:=hbound s a b
  have h2:=hbound (s+L) a b
  omega

def periodic {k:Nat} (N:Nat) (w:Fin N→Fin k) (hN:0<N) (i:Nat):Fin k :=
  w ⟨i%N,Nat.mod_lt _ hN⟩

def periodicPot {k:Nat} (N:Nat) (p:Fin N→Fin k→Int) (hN:0<N) (i:Nat) (a:Fin k):Int :=
  p ⟨i%N,Nat.mod_lt _ hN⟩ a

def nextResidue {N:Nat} (hN:0<N) (i:Fin N):Fin N :=
  ⟨(i.val+1)%N,Nat.mod_lt _ hN⟩

theorem bound_of_finite {k n N:Nat} (hN:0<N) (w:Fin N→Fin k) (p:Fin N→Fin k→Int)
    (lo:Fin k→Fin k→Int)
    (hstep:∀ i a b,p (nextResidue hN i) a-p (nextResidue hN i) b-(p i a-p i b)=
        (if w i=a then 1 else 0)-(if w i=b then 1 else 0))
    (hbound:∀ i a b,lo a b≤p i a-p i b ∧ p i a-p i b≤lo a b+n) :
    ∀ s L a b,occ (periodic N w hN) a s L≤occ (periodic N w hN) b s L+n := by
  apply bound_of_potential _ (periodicPot N p hN) lo
  · intro i a b
    have H:=hstep ⟨i%N,Nat.mod_lt _ hN⟩ a b
    unfold periodic periodicPot
    unfold nextResidue at H
    have E:(i%N+1)%N=(i+1)%N:=Nat.mod_add_mod i N 1
    simpa only [E] using H
  · intro i a b
    exact hbound ⟨i%N,Nat.mod_lt _ hN⟩ a b

end FiniteBalance
#print axioms FiniteBalance.bound_of_finite
