import QuaternaryCoreIndex
import QuaternaryFinal

namespace QuaternaryCoreStep
open Equiv Equiv.Perm QuaternaryRegister QuaternaryCoreIndex
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def tri (q:Fin 4) : Perm (Fin 4) :=
  if q=0 then swap 1 3 * swap 1 2
  else if q=1 then swap 0 2 * swap 0 1
  else if q=2 then swap 0 3 * swap 0 1
  else swap 0 3 * swap 0 2

def sigma (n:Nat) (hn:3≤n) : Perm (Ix n) where
  toFun x:=if x.2.2=r1 n hn then (tri x.2.1 x.1,x.2) else x
  invFun x:=if x.2.2=r1 n hn then ((tri x.2.1).symm x.1,x.2) else x
  left_inv x:=by rcases x with ⟨g,q,r⟩; by_cases h:r=r1 n hn <;> simp [h]
  right_inv x:=by rcases x with ⟨g,q,r⟩; by_cases h:r=r1 n hn <;> simp [h]

def G (n:Nat) (hn:3≤n) : Perm (Ix n) := N n (by omega)*sigma n hn

def base (g q:Fin 4) : Fin 4 :=
  if g=0 then (if q=0∨q=1 then 3 else if q=2 then 0 else 2)
  else if g=1 then (if q=0∨q=3 then 3 else if q=1 then 0 else 2)
  else if g=2 then (if q=0 then 0 else if q=1 then 2 else 3)
  else (if q=0 then 2 else if q=1∨q=2 then 3 else 0)

def depth {n:Nat} (x:Ix n) : Fin 4 :=
  if x.2.2.val=n then base x.1 (x.2.1+1) else base x.1 x.2.1

theorem G_eq {n:Nat} (hn:3≤n) (x:Ix n) : G n hn x=next (sigma n hn x) := rfl

theorem sigma_r1 {n:Nat} (hn:3≤n) (g q:Fin 4):
    sigma n hn (g,q,r1 n hn)=(tri q g,q,r1 n hn) := by simp [sigma]
theorem sigma_other {n:Nat} (hn:3≤n) (g q:Fin 4) (r:Fin (n+1)) (hr:r≠r1 n hn):
    sigma n hn (g,q,r)=(g,q,r) := by simp [sigma,hr]

theorem next_r1 {n:Nat} (hn:3≤n) (g q:Fin 4) :
    next (g,q,r1 n hn)=(g,q,rLast n) := by
  unfold next
  split
  · rename_i h;have h':n-1=n:=h;omega
  · congr 2;apply Fin.ext;simp [r1,rLast];omega
theorem next_last {n:Nat} (g q:Fin 4): next (g,q,rLast n)=(g,q+1,0) := by simp [next,rLast]
theorem next_early {n:Nat} (hn:3≤n) (g q:Fin 4) (r:Fin (n+1)) (hr:r.val<n-1):
    next (g,q,r)=(g,q,⟨r.val+1,by omega⟩) := by simp [next,show r.val≠n by omega]

theorem word_index {n:Nat} (x:Ix n) (i:Fin (n+1)):
    word x i=(if h:i.val+x.2.2.val<n+1 then seed n x.1 ⟨i.val+x.2.2.val,h⟩
      else seed n x.1 ⟨i.val+x.2.2.val-(n+1),by have hi:=i.isLt;have hr:=x.2.2.isLt;omega⟩+1)+x.2.1 := by
  unfold word translateQ
  rw [pow_index (seed n x.1) x.2.2.val (by have h:=x.2.2.isLt;omega)]

theorem word_head {n:Nat} (x:Ix n) : head (word x)=seed n x.1 x.2.2+x.2.1 := by
  unfold head
  rw [word_index]
  simp [x.2.2.isLt]

theorem sigma_tail {n:Nat} (hn:3≤n) (x:Ix n) (i:Fin n) :
    word (sigma n hn x) i.succ=word x i.succ := by
  rcases x with ⟨g,q,r⟩
  by_cases h:r=r1 n hn
  · subst r
    rw [sigma_r1,word_index,word_index]
    have hi:=i.isLt
    simp [seed,r1,show i.val+1+(n-1)≠n-1 by omega,show i.val+1+(n-1)-(n+1)≠n-1 by omega]
  · rw [sigma_other hn g q r h]

theorem tri_depth (g q:Fin 4):
    (tri q g=g ∧ base g (q+1)=base g q) ∨
    (base g q=tri q g+q+1 ∧ base (tri q g) (q+1)=g+q+1) := by fin_cases g <;> fin_cases q <;> decide

theorem depth_valid {n:Nat} (hn:3≤n) (x:Ix n) :
    (sigma n hn x=x ∧ depth (next x)=depth x) ∨
    (depth x=head (word (sigma n hn x))+1 ∧
      depth (next (sigma n hn x))=head (word x)+1) := by
  rcases x with ⟨g,q,r⟩
  have hr:=r.isLt
  by_cases h:r=r1 n hn
  · subst r
    rw [sigma_r1,next_r1,next_r1]
    simp [depth,word_head,seed,r1,rLast,show n-1≠n by omega]
    exact tri_depth g q
  · rw [sigma_other hn g q r h]
    left
    refine ⟨rfl,?_⟩
    by_cases e:r=rLast n
    · subst r
      rw [next_last]
      simp [depth,rLast,show 0≠n by omega]
    · have he:r.val<n-1:=by
        have H:r.val≠n-1:=fun he=>h (Fin.ext he)
        have J:r.val≠n:=fun he=>e (Fin.ext he)
        omega
      rw [next_early hn g q r he]
      simp [depth,show r.val≠n by omega,show r.val+1≠n by omega]

theorem word_sigma {n:Nat} (hn:3≤n) (x:Ix n)
    (h:depth x=head (word (sigma n hn x))+1) :
    word (sigma n hn x)=changeHead (word x) (depth x-(head (word x)+1)) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · change head (word (sigma n hn x)) = head (word x)+(depth x-(head (word x)+1))
    rw [h]
    abel
  · simp [changeHead,sigma_tail hn x j]

end QuaternaryCoreStep
#print axioms QuaternaryCoreStep.depth_valid
