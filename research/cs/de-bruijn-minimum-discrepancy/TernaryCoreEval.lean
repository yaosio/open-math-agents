import TernaryCoreStep

namespace TernaryCoreEval
open Equiv Equiv.Perm TernaryCoreIndex TernaryCoreStep

theorem sigma_r2 (n:Nat) (hn:3 ≤ n) (g:Fin 4) (q:Fin 3) :
    sigmaMap n hn (g,q,r2 n hn)=(triG g,q,r2 n hn) := by simp [sigmaMap]

def sig_r1 (n:Nat) (hn:3 ≤ n) (g:Fin 4) (q:Fin 3) : Ix n :=
    if g=0 ∧ q=0 then A1 n hn
    else if g=1 ∧ q=0 then A0 n hn
    else if g=1 ∧ q=2 then B0 n
    else if g=2 ∧ q=0 then C0 n
    else (g,q,r1 n hn)

theorem sigma_r1 (n:Nat) (hn:3 ≤ n) (g:Fin 4) (q:Fin 3) :
    sigmaMap n hn (g,q,r1 n hn)=sig_r1 n hn g q := by
  have H:=r_ne n hn
  simp [sigmaMap,sig_r1,A0,A1,B0,B1,C0,C1,H.1.symm,H.2.2]

def sig_last (n:Nat) (hn:3 ≤ n) (g:Fin 4) (q:Fin 3) : Ix n :=
    if g=0 ∧ q=2 then B1 n hn
    else if g=1 ∧ q=0 then C1 n hn
    else (g,q,rLast n)

theorem sigma_last (n:Nat) (hn:3 ≤ n) (g:Fin 4) (q:Fin 3) :
    sigmaMap n hn (g,q,rLast n)=sig_last n hn g q := by
  have H:=r_ne n hn
  simp [sigmaMap,sig_last,A0,A1,B0,B1,C0,C1,H.2.1.symm,H.2.2.symm]

theorem next_r2 (n:Nat) (hn:3 ≤ n) (g:Fin 4) (q:Fin 3) :
    next (g,q,r2 n hn)=(g,q,r1 n hn) := by
  unfold next
  split
  · rename_i h; have h' : n-2=n := h; omega
  · congr 2; apply Fin.ext; simp [r2,r1]; omega

theorem next_r1 (n:Nat) (hn:3 ≤ n) (g:Fin 4) (q:Fin 3) :
    next (g,q,r1 n hn)=(g,q,rLast n) := by
  unfold next
  split
  · rename_i h; have h' : n-1=n := h; omega
  · congr 2; apply Fin.ext; simp [r1,rLast]; omega

theorem next_last (n:Nat) (g:Fin 4) (q:Fin 3) :
    next (g,q,rLast n)=(g,q+1,0) := by simp [next,rLast]

theorem next_early (n:Nat) (hn:3 ≤ n) (g:Fin 4) (q:Fin 3) (r:Fin (n+1))
    (h:r.val < n-2) : next (g,q,r)=(g,q,⟨r.val+1,by omega⟩) := by
  unfold next
  simp [show r.val≠n by omega]

end TernaryCoreEval
#print axioms TernaryCoreEval.sigma_last
