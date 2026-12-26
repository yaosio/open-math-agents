import QuaternarySevenStep
namespace QuaternarySevenValid
open Equiv Equiv.Perm QuaternaryRegister QuaternarySevenIndex QuaternarySevenStep
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem next_r2 {n:Nat} (hn:4≤n) (g:Fin 7)(q:Fin 4):
    next (g,q,r2 n hn)=(g,q,r1 n hn):=by
  unfold next
  split
  · rename_i h;have H:n-2=n:=h;omega
  · congr 2;apply Fin.ext;simp [r2,r1];omega
theorem next_r1 {n:Nat} (hn:4≤n) (g:Fin 7)(q:Fin 4):
    next (g,q,r1 n hn)=(g,q,rLast n):=by
  unfold next
  split
  · rename_i h;have H:n-1=n:=h;omega
  · congr 2;apply Fin.ext;simp [r1,rLast];omega
theorem next_last {n:Nat} (g:Fin 7)(q:Fin 4):
    next (g,q,rLast n)=(g,q+1,0):=by simp [next,rLast]
theorem next_zero {n:Nat} (hn:4≤n) (g:Fin 7)(q:Fin 4):
    next (g,q,(0:Fin (n+1)))=(g,q,1):=by
  unfold next
  split
  · rename_i h;have H:0=n:=h;omega
  · congr 2;apply Fin.ext;simp [Fin.val_one,Nat.mod_eq_of_lt (show 1<n+1 by omega)]
theorem tri_eval (g:Fin 7)(q:Fin 4):
    tri q g = (if q=0 then (if g=1 then 2 else if g=2 then 3 else if g=3 then 1 else g)
      else if q=1 then (if g=0 then 1 else if g=1 then 2 else if g=2 then 0 else g)
      else if q=2 then (if g=0 then 1 else if g=1 then 3 else if g=3 then 0 else g)
      else (if g=0 then 2 else if g=2 then 3 else if g=3 then 0 else g)):=by fin_cases g <;> fin_cases q <;> decide

theorem word_index {n:Nat} (x:Ix n) (i:Fin (n+1)):
    word x i=(if h:i.val+x.2.2.val<n+1 then seed n x.1 ⟨i.val+x.2.2.val,h⟩
      else seed n x.1 ⟨i.val+x.2.2.val-(n+1),by have hi:=i.isLt;have hr:=x.2.2.isLt;omega⟩+1)+x.2.1 := by
  unfold word translateQ
  rw [pow_index (seed n x.1) x.2.2.val (by have h:=x.2.2.isLt;omega)]

theorem word_head {n:Nat} (x:Ix n) : head (word x)=seed n x.1 x.2.2+x.2.1 := by
  unfold head
  rw [word_index]
  simp [x.2.2.isLt]

theorem sigma_tail {n:Nat} (hn:4≤n) (x:Ix n) (i:Fin n) :
    word (sigma n hn x) i.succ=word x i.succ := by
  rcases x with ⟨g,q,r⟩
  have hr:=r.isLt
  have hi:=i.isLt
  by_cases h0:r=0
  · subst r
    rw [sigma_zero]
    fin_cases g <;> fin_cases q <;> simp [sig_zero,EC,EF,EJ]
    all_goals rw [word_index,word_index]
    all_goals simp [seed,r1,r2,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega] <;> (try split_ifs) <;> (try simp) <;> (try split_ifs) <;> first | omega | decide
  · by_cases h1:r=r1 n hn
    · subst r
      rw [sigma_r1,tri_eval]
      fin_cases g <;> fin_cases q <;> simp
      all_goals rw [word_index,word_index]
      all_goals simp [seed,r1,show i.val+1+(n-1)≠n-1 by omega,show i.val+1+(n-1)-(n+1)≠n-1 by omega] <;> (try split_ifs) <;> (try simp) <;> (try split_ifs) <;> first | omega | decide
    · by_cases h2:r=r2 n hn
      · subst r
        rw [sigma_r2]
        fin_cases g <;> fin_cases q <;> simp [sig_r2,EG,EH,EK,EL]
        all_goals rw [word_index,word_index]
        all_goals by_cases h0:i.val=0 <;> by_cases h1:i.val=1
        all_goals (try omega)
        all_goals simp [seed,r2,show i.val+1+(n-2)≠n-2 by omega,show i.val+1+(n-2)-(n+1)≠n-2 by omega,
          show i.val+1+(n-2)-(n+1)≠n-1 by omega,show i.val+1+(n-2)-(n+1)≠n by omega] <;>
          (try split_ifs) <;> (try simp) <;>
          (try simp only [show (i.val+1+(n-2)=n-1)↔i.val=0 by omega,
            show (i.val+1+(n-2)=n)↔i.val=1 by omega,h0,h1,if_true,if_false]) <;>
          (try simp [show 0+1+(n-2)≠n by omega,show 1+1+(n-2)=n by omega,ite_self]) <;>
          first | omega | decide
      · by_cases hL:r=rLast n
        · subst r
          rw [sigma_last]
          fin_cases g <;> fin_cases q <;> simp [sig_last,EA,EB,ED,EE,EI]
          all_goals rw [word_index,word_index]
          all_goals simp [seed,rLast,show n≠n-2 by omega,show n≠n-1 by omega,
            show i.val+1+n-(n+1)≠n by omega] <;> (try split_ifs) <;> (try simp) <;> (try split_ifs) <;> (try simp [show i.val+1+n-(n+1)≠n-1 by omega,ite_self]) <;> first | omega | (split <;> decide) | (simp [dite_eq_ite] <;> decide) | (change (3:Fin 4) = (if i.val+1+n-(n+1)=n-1 then 0 else 0)+1+2; simp) | (symm; change (3:Fin 4) = (if i.val+1+n-(n+1)=n-1 then 0 else 0)+1+2; simp) | decide
        · rw [sigma_early hn g q r h0 h1 h2 hL]

theorem depth_valid {n:Nat} (hn:4≤n) (x:Ix n) :
    (sigma n hn x=x ∧ depth (next x)=depth x) ∨
    (depth x=head (word (sigma n hn x))+1 ∧
      depth (next (sigma n hn x))=head (word x)+1) := by
  rcases x with ⟨g,q,r⟩
  have hr:=r.isLt
  have A:0≠n:=by omega
  have B:n-1≠n:=by omega
  have C:n-2≠n:=by omega
  have D:0≠n-1:=by omega
  have E:0≠n-2:=by omega
  have H:1≠n:=by omega
  have J:n≠n-2:=by omega
  have K:n≠n-1:=by omega
  have M:n-1≠n-2:=by omega
  have Q:n-2≠n-1:=by omega
  by_cases h0:r=0
  · subst r
    rw [sigma_zero]
    fin_cases g <;> fin_cases q <;> simp [sig_zero,EC,EF,EJ,next_zero hn,next_last] <;>
      simp [depth,base,word_head,seed,r1,r2,rLast,A,B,C,D,E,H,J,K,M,Q,Nat.mod_eq_of_lt (show 1<n+1 by omega)] <;> decide
  · by_cases h1:r=r1 n hn
    · subst r
      rw [sigma_r1,tri_eval]
      fin_cases g <;> fin_cases q <;> simp [next_r1 hn] <;>
        simp [depth,base,word_head,seed,r1,r2,rLast,A,B,C,D,E,H,J,K,M,Q,Nat.mod_eq_of_lt (show 1<n+1 by omega)] <;> decide
    · by_cases h2:r=r2 n hn
      · subst r
        rw [sigma_r2]
        fin_cases g <;> fin_cases q <;> simp [sig_r2,EG,EH,EK,EL,next_r2 hn] <;>
          simp [depth,base,word_head,seed,r1,r2,rLast,A,B,C,D,E,H,J,K,M,Q,Nat.mod_eq_of_lt (show 1<n+1 by omega)] <;> decide
      · by_cases hL:r=rLast n
        · subst r
          rw [sigma_last]
          fin_cases g <;> fin_cases q <;> simp [sig_last,EA,EB,ED,EE,EI,next_last,next_zero hn] <;>
            simp [depth,base,word_head,seed,r1,r2,rLast,A,B,C,D,E,H,J,K,M,Q,Nat.mod_eq_of_lt (show 1<n+1 by omega)] <;> decide
        · rw [sigma_early hn g q r h0 h1 h2 hL]
          left
          refine ⟨rfl,?_⟩
          have H1:r.val≠n-1:=fun he=>h1 (Fin.ext he)
          have H2:r.val≠n:=fun he=>hL (Fin.ext he)
          simp [next,depth,H2,show r.val+1≠n by omega]

theorem word_sigma {n:Nat} (hn:4≤n) (x:Ix n)
    (h:depth x=head (word (sigma n hn x))+1) :
    word (sigma n hn x)=changeHead (word x) (depth x-(head (word x)+1)) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · change head (word (sigma n hn x)) = head (word x)+(depth x-(head (word x)+1))
    rw [h]
    abel
  · simp [changeHead,sigma_tail hn x j]

end QuaternarySevenValid
#print axioms QuaternarySevenValid.depth_valid
