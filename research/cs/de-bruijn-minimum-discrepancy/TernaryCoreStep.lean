import TernaryCoreIndex
import TernaryGreedy

namespace TernaryCoreStep
open Equiv Equiv.Perm TernaryRegister TernaryCoreIndex TernaryGreedy

def triG : Perm (Fin 4) := swap 0 2 * swap 0 3

def tri (n:Nat) (hn:3≤n) : Perm (Ix n) where
  toFun x:=if x.2.2=r2 n hn then (triG x.1,x.2) else x
  invFun x:=if x.2.2=r2 n hn then (triG.symm x.1,x.2) else x
  left_inv x:=by
    by_cases h:x.2.2=r2 n hn <;> simp [h]
  right_inv x:=by
    by_cases h:x.2.2=r2 n hn <;> simp [h]

def A0 (n:Nat) (hn:3≤n) : Ix n := (0,0,r1 n hn)
def A1 (n:Nat) (hn:3≤n) : Ix n := (1,0,r1 n hn)
def B0 (n:Nat) : Ix n := (0,2,rLast n)
def B1 (n:Nat) (hn:3≤n) : Ix n := (1,2,r1 n hn)
def C0 (n:Nat) : Ix n := (1,0,rLast n)
def C1 (n:Nat) (hn:3≤n) : Ix n := (2,0,r1 n hn)

def sigma (n:Nat) (hn:3≤n) : Perm (Ix n) :=
  swap (C0 n) (C1 n hn) * swap (B0 n) (B1 n hn) * swap (A0 n hn) (A1 n hn) * tri n hn

def G (n:Nat) (hn:3≤n) : Perm (Ix n) := N n (by omega) * sigma n hn

def depth {n:Nat} (x:Ix n) : Fin 3 :=
  if x.1=1 then 1 else
    (if x.1=0 then 2 else if x.1=2 then 1 else 0) + x.2.1 +
      (if x.2.2.val≤n-2 then 0 else 1)

-- Equivalent piecewise description for direct verification.
def sigmaMap (n:Nat) (hn:3≤n) (x:Ix n) : Ix n :=
  if x.2.2=r2 n hn then (triG x.1,x.2)
  else if x=A0 n hn then A1 n hn else if x=A1 n hn then A0 n hn
  else if x=B0 n then B1 n hn else if x=B1 n hn then B0 n
  else if x=C0 n then C1 n hn else if x=C1 n hn then C0 n
  else x

theorem r_ne (n:Nat) (hn:3≤n) :
    r2 n hn≠r1 n hn ∧ r2 n hn≠rLast n ∧ r1 n hn≠rLast n := by
  constructor
  · intro h; have E:=congrArg Fin.val h; change n-2=n-1 at E;omega
  · constructor
    · intro h; have E:=congrArg Fin.val h; change n-2=n at E;omega
    · intro h; have E:=congrArg Fin.val h; change n-1=n at E;omega

theorem sigma_eq (n:Nat) (hn:3≤n) (x:Ix n) : sigma n hn x=sigmaMap n hn x := by
  have H:=r_ne n hn
  rcases x with ⟨g,q,r⟩
  by_cases hr:r=r2 n hn
  · subst r
    simp [sigma,sigmaMap,tri,mul_apply,swap_apply_def,A0,A1,B0,B1,C0,C1,H.1,H.2.1]
  · simp [sigma,sigmaMap,tri,mul_apply,swap_apply_def,hr]
    split_ifs <;> simp_all [A0,A1,B0,B1,C0,C1] <;> grind

theorem G_eq (n:Nat) (hn:3≤n) (x:Ix n) : G n hn x=next (sigmaMap n hn x) := by
  change next (sigma n hn x)=_
  rw [sigma_eq]

theorem word_index {n:Nat} (x:Ix n) (i:Fin (n+1)) :
    word x i =
    (if h:i.val+x.2.2.val<n+1 then seed n x.1 ⟨i.val+x.2.2.val,h⟩
      else seed n x.1 ⟨i.val+x.2.2.val-(n+1),by have hi:=i.isLt;have hr:=x.2.2.isLt;omega⟩+1)+x.2.1 := by
  unfold word translate
  rw [pow_index (seed n x.1) x.2.2.val (by have h:=x.2.2.isLt;omega)]

theorem word_head {n:Nat} (x:Ix n) : head (word x)=seed n x.1 x.2.2+x.2.1 := by
  unfold head
  rw [word_index]
  simp [x.2.2.isLt]

end TernaryCoreStep
#print axioms TernaryCoreStep.G_eq
