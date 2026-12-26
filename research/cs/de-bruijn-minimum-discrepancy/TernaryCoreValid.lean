import TernaryCoreEval

namespace TernaryCoreValid
open Equiv Equiv.Perm TernaryRegister TernaryCoreIndex TernaryCoreStep TernaryCoreEval
set_option maxRecDepth 10000
set_option maxHeartbeats 0

@[simp] theorem tri0 : triG 0=3 := by decide
@[simp] theorem tri1 : triG 1=1 := by decide
@[simp] theorem tri2 : triG 2=0 := by decide
@[simp] theorem tri3 : triG 3=2 := by decide

theorem sigma_tail {n:Nat} (hn:3≤n) (x:Ix n) (i:Fin n) :
    word (sigmaMap n hn x) i.succ = word x i.succ := by
  rcases x with ⟨g,q,r⟩
  have hr:=r.isLt
  have hi:=i.isLt
  have h21:n-2+1=n-1:=by omega
  have h10:n-1+1=n:=by omega
  have h20:n-2≠n:=by omega
  have h10':n-1≠n:=by omega
  have h21':n-2≠n-1:=by omega
  have hn0:0<n-2:=by omega
  have hN:n-2<n-1:=by omega
  have H:=r_ne n hn
  by_cases e2:r=r2 n hn
  · subst r
    rw [sigma_r2]
    fin_cases g <;> simp only [tri0,tri1,tri2,tri3]
    all_goals try rfl
    all_goals rw [word_index,word_index]
    all_goals simp [seed,r2,r1,rLast] <;> (try split_ifs) <;> first | omega | rfl | decide
  · by_cases e1:r=r1 n hn
    · subst r
      rw [sigma_r1]
      fin_cases g <;> fin_cases q <;> simp [sig_r1,A0,A1,B0,C0]
      all_goals rw [word_index,word_index]
      all_goals simp [seed,r2,r1,rLast] <;> (try split_ifs) <;> first | omega | rfl | decide
    · by_cases e0:r=rLast n
      · subst r
        rw [sigma_last]
        fin_cases g <;> fin_cases q <;> simp [sig_last,B1,C1]
        all_goals rw [word_index,word_index]
        all_goals simp [seed,r2,r1,rLast] <;> (try split_ifs) <;> first | omega | rfl | decide
      · have HS:sigmaMap n hn (g,q,r)=(g,q,r):=by
          simp [sigmaMap,A0,A1,B0,B1,C0,C1,e2,e1,e0]
        rw [HS]

theorem depth_valid {n:Nat} (hn:3≤n) (x:Ix n) :
    (sigmaMap n hn x=x ∧ depth (next x)=depth x) ∨
    (depth x=head (word (sigmaMap n hn x))+1 ∧
      depth (next (sigmaMap n hn x))=head (word x)+1) := by
  rcases x with ⟨g,q,r⟩
  have hr:=r.isLt
  have h21:n-2+1=n-1:=by omega
  have h10:n-1+1=n:=by omega
  have h20:n-2≠n:=by omega
  have h10':n-1≠n:=by omega
  have h21':n-2≠n-1:=by omega
  have hn0:0<n-2:=by omega
  have hN:n-2<n-1:=by omega
  have H:=r_ne n hn
  have h2le:n-2≤n-2:=le_rfl
  have h1le:¬n-1≤n-2:=by omega
  have h0le:¬n≤n-2:=by omega
  have h00:0≤n-2:=by omega
  have h2v:r2 n hn ≠ rLast n := H.2.1
  by_cases e2:r=r2 n hn
  · subst r
    rw [sigma_r2]
    fin_cases g <;> fin_cases q <;>
      simp only [tri0,tri1,tri2,tri3,next_r2] <;> simp [depth,word_head,seed,r2,r1,rLast,h2le,h1le,h0le,h00,h20,h21',h10'] <;>
      first | omega | decide
  · by_cases e1:r=r1 n hn
    · subst r
      rw [sigma_r1]
      fin_cases g <;> fin_cases q <;>
        simp [sig_r1,A0,A1,B0,C0,next_r1,next_last] <;> simp [depth,word_head,seed,r2,r1,rLast,h2le,h1le,h0le,h00,h20,h21',h10',show n-1≠n-2 by omega,show 0≠n by omega,show 0≠n-1 by omega,show 0≠n-2 by omega] <;>
        first | omega | decide
    · by_cases e0:r=rLast n
      · subst r
        rw [sigma_last]
        fin_cases g <;> fin_cases q <;>
          simp [sig_last,B1,C1,next_r1,next_last] <;> simp [depth,word_head,seed,r2,r1,rLast,h2le,h1le,h0le,h00,h20,h21',h10',show n-1≠n-2 by omega,show 0≠n by omega,show 0≠n-1 by omega,show 0≠n-2 by omega] <;>
          first | omega | decide
      · have hr2:r.val<n-2:=by
          have H0:r.val≠n:=fun he=>e0 (Fin.ext he)
          have H1:r.val≠n-1:=fun he=>e1 (Fin.ext he)
          have H2:r.val≠n-2:=fun he=>e2 (Fin.ext he)
          omega
        have HS:sigmaMap n hn (g,q,r)=(g,q,r):=by
          simp [sigmaMap,A0,A1,B0,B1,C0,C1,e2,e1,e0]
        left
        refine ⟨HS,?_⟩
        rw [next_early n hn g q r hr2]
        simp [depth,show r.val≤n-2 by omega,show r.val+1≤n-2 by omega]

theorem word_sigma {n:Nat} (hn:3≤n) (x:Ix n)
    (h:depth x=head (word (sigmaMap n hn x))+1) :
    word (sigmaMap n hn x) =
      changeHead (word x) (depth x-(head (word x)+1)) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · change head (word (sigmaMap n hn x)) = head (word x)+(depth x-(head (word x)+1))
    rw [h]
    abel
  · simp [changeHead,sigma_tail hn x j]

end TernaryCoreValid
#print axioms TernaryCoreValid.sigma_tail
#print axioms TernaryCoreValid.depth_valid
