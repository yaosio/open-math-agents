import QuaternarySevenCore
import QuaternaryMarker
namespace QuaternaryCoreClassify
open Equiv Equiv.Perm QuaternaryRegister QuaternarySevenIndex QuaternarySevenValid
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def rep (n:Nat) (a:Fin 9) : State n:=fun i=>
 if a=0 then 0 else if a=1 then (if i.val=n-1 then 1 else 0)
 else if a=2 then (if i.val=n-1 then 2 else 0)
 else if a=3 then (if i.val=n then 0 else 1)
 else if a=4 then (if i.val=n-2 then 1 else 0)
 else if a=5 then (if i.val=n then 0 else if i.val=n-2 then 2 else 1)
 else if a=6 then (if i.val=0∨i.val=n then 0 else 1)
 else if a=7 then (if i.val=0 then 2 else 0)
 else (if i.val=0 then 2 else if i.val=n-1 then 1 else 0)

def Admissible {n:Nat} (s:State n):Prop :=
  s (Fin.last n)=0∧(∀ i,s i≠3)∧∀ i j,s i=2→s j=2→i=j

theorem before_plateau {n:Nat} (hn:4≤n) (g:Fin 7)(q:Fin 4)(r:Fin (n+1))
    (h:Admissible (word (g,q,r))) : r.val=0∨n-2≤r.val := by
  by_contra! H
  have hr:=r.isLt
  have L:word (g,q,r) (Fin.last n)=1+q:=by
    rw [word_index]
    simp [seed,show ¬n+r.val<n+1 by omega,show n+r.val-(n+1)=r.val-1 by omega,
      show r.val-1≠n-1 by omega,show r.val-1≠n-2 by omega,show r.val-1≠n by omega]
  have Q:q=3:=by
    have K:=h.1
    rw [L] at K
    fin_cases q <;> simp_all
  have E:word (g,q,r) 0=3:=by
    change head (word (g,q,r))=3
    rw [word_head]
    simp [seed,Q,show r.val≠n-1 by omega,show r.val≠n-2 by omega,show r.val≠n by omega]
  exact h.2.1 0 E


theorem c00 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (0,q,(0:Fin (n+1))))) :
    ∃ a:Fin 9,word (0,q,(0:Fin (n+1)))=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=0:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  refine ⟨0,?_⟩
  funext i
  rw [word_index]
  have hi:=i.isLt
  by_cases H0:i.val=0 <;> by_cases H1:i.val=1 <;> by_cases H2:i.val=2 <;> by_cases HL:i.val=n <;>
    by_cases HP:i.val=n-1 <;> by_cases HT:i.val=n-2
  all_goals (try omega)
  all_goals simp [rep,seed,r2,r1,rLast,H0,H1,H2,HL,HP,HT,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp_all) <;> (try omega) <;> rfl

theorem c01 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (1,q,(0:Fin (n+1))))) :
    ∃ a:Fin 9,word (1,q,(0:Fin (n+1)))=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=0:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  refine ⟨1,?_⟩
  funext i
  rw [word_index]
  have hi:=i.isLt
  by_cases H0:i.val=0 <;> by_cases H1:i.val=1 <;> by_cases H2:i.val=2 <;> by_cases HL:i.val=n <;>
    by_cases HP:i.val=n-1 <;> by_cases HT:i.val=n-2
  all_goals (try omega)
  all_goals simp [rep,seed,r2,r1,rLast,H0,H1,H2,HL,HP,HT,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp_all) <;> (try omega) <;> rfl

theorem c02 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (2,q,(0:Fin (n+1))))) :
    ∃ a:Fin 9,word (2,q,(0:Fin (n+1)))=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=0:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  refine ⟨2,?_⟩
  funext i
  rw [word_index]
  have hi:=i.isLt
  by_cases H0:i.val=0 <;> by_cases H1:i.val=1 <;> by_cases H2:i.val=2 <;> by_cases HL:i.val=n <;>
    by_cases HP:i.val=n-1 <;> by_cases HT:i.val=n-2
  all_goals (try omega)
  all_goals simp [rep,seed,r2,r1,rLast,H0,H1,H2,HL,HP,HT,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp_all) <;> (try omega) <;> rfl

theorem c03 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (3,q,(0:Fin (n+1))))) :
    ∃ a:Fin 9,word (3,q,(0:Fin (n+1)))=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=0:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨n-1,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c04 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (4,q,(0:Fin (n+1))))) :
    ∃ a:Fin 9,word (4,q,(0:Fin (n+1)))=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=1:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  refine ⟨3,?_⟩
  funext i
  rw [word_index]
  have hi:=i.isLt
  by_cases H0:i.val=0 <;> by_cases H1:i.val=1 <;> by_cases H2:i.val=2 <;> by_cases HL:i.val=n <;>
    by_cases HP:i.val=n-1 <;> by_cases HT:i.val=n-2
  all_goals (try omega)
  all_goals simp [rep,seed,r2,r1,rLast,H0,H1,H2,HL,HP,HT,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp_all) <;> (try omega) <;> rfl

theorem c05 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (5,q,(0:Fin (n+1))))) :
    ∃ a:Fin 9,word (5,q,(0:Fin (n+1)))=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=0:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  refine ⟨4,?_⟩
  funext i
  rw [word_index]
  have hi:=i.isLt
  by_cases H0:i.val=0 <;> by_cases H1:i.val=1 <;> by_cases H2:i.val=2 <;> by_cases HL:i.val=n <;>
    by_cases HP:i.val=n-1 <;> by_cases HT:i.val=n-2
  all_goals (try omega)
  all_goals simp [rep,seed,r2,r1,rLast,H0,H1,H2,HL,HP,HT,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp_all) <;> (try omega) <;> rfl

theorem c06 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (6,q,(0:Fin (n+1))))) :
    ∃ a:Fin 9,word (6,q,(0:Fin (n+1)))=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=1:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  refine ⟨5,?_⟩
  funext i
  rw [word_index]
  have hi:=i.isLt
  by_cases H0:i.val=0 <;> by_cases H1:i.val=1 <;> by_cases H2:i.val=2 <;> by_cases HL:i.val=n <;>
    by_cases HP:i.val=n-1 <;> by_cases HT:i.val=n-2
  all_goals (try omega)
  all_goals simp [rep,seed,r2,r1,rLast,H0,H1,H2,HL,HP,HT,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp_all) <;> (try omega) <;> rfl

theorem c10 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (0,q,r2 n hn))) :
    ∃ a:Fin 9,word (0,q,r2 n hn)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨0,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c11 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (1,q,r2 n hn))) :
    ∃ a:Fin 9,word (1,q,r2 n hn)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨0,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c12 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (2,q,r2 n hn))) :
    ∃ a:Fin 9,word (2,q,r2 n hn)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨0,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c13 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (3,q,r2 n hn))) :
    ∃ a:Fin 9,word (3,q,r2 n hn)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨0,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c14 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (4,q,r2 n hn))) :
    ∃ a:Fin 9,word (4,q,r2 n hn)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨0,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c15 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (5,q,r2 n hn))) :
    ∃ a:Fin 9,word (5,q,r2 n hn)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨1,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c16 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (6,q,r2 n hn))) :
    ∃ a:Fin 9,word (6,q,r2 n hn)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨1,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c20 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (0,q,r1 n hn))) :
    ∃ a:Fin 9,word (0,q,r1 n hn)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨0,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c21 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (1,q,r1 n hn))) :
    ∃ a:Fin 9,word (1,q,r1 n hn)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨1,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c22 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (2,q,r1 n hn))) :
    ∃ a:Fin 9,word (2,q,r1 n hn)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨1,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c23 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (3,q,r1 n hn))) :
    ∃ a:Fin 9,word (3,q,r1 n hn)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨1,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c24 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (4,q,r1 n hn))) :
    ∃ a:Fin 9,word (4,q,r1 n hn)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨0,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c25 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (5,q,r1 n hn))) :
    ∃ a:Fin 9,word (5,q,r1 n hn)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=2:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨2,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c26 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (6,q,r1 n hn))) :
    ∃ a:Fin 9,word (6,q,r1 n hn)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=2:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨2,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c30 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (0,q,rLast n))) :
    ∃ a:Fin 9,word (0,q,rLast n)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨0,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c31 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (1,q,rLast n))) :
    ∃ a:Fin 9,word (1,q,rLast n)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=2:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨1,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c32 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (2,q,rLast n))) :
    ∃ a:Fin 9,word (2,q,rLast n)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=1:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  have E:(⟨1,by omega⟩:Fin (n+1))=(⟨2,by omega⟩:Fin (n+1)):=H.2.2 _ _ (by rw [word_index];simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,show 1+n-(n+1)≠n-1 by omega]) (by rw [word_index];simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,show 2+n-(n+1)≠n-1 by omega])
  have K:=congrArg Fin.val E
  change 1=2 at K
  contradiction

theorem c33 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (3,q,rLast n))) :
    ∃ a:Fin 9,word (3,q,rLast n)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=0:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  refine ⟨6,?_⟩
  funext i
  rw [word_index]
  have hi:=i.isLt
  by_cases H0:i.val=0 <;> by_cases H1:i.val=1 <;> by_cases H2:i.val=2 <;> by_cases HL:i.val=n <;>
    by_cases HP:i.val=n-1 <;> by_cases HT:i.val=n-2
  all_goals (try omega)
  all_goals simp [rep,seed,r2,r1,rLast,H0,H1,H2,HL,HP,HT,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp_all) <;> (try omega) <;> rfl

theorem c34 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (4,q,rLast n))) :
    ∃ a:Fin 9,word (4,q,rLast n)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  refine ⟨7,?_⟩
  funext i
  rw [word_index]
  have hi:=i.isLt
  by_cases H0:i.val=0 <;> by_cases H1:i.val=1 <;> by_cases H2:i.val=2 <;> by_cases HL:i.val=n <;>
    by_cases HP:i.val=n-1 <;> by_cases HT:i.val=n-2
  all_goals (try omega)
  all_goals simp [rep,seed,r2,r1,rLast,H0,H1,H2,HL,HP,HT,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp_all) <;> (try omega) <;> rfl

theorem c35 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (5,q,rLast n))) :
    ∃ a:Fin 9,word (5,q,rLast n)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  exfalso
  apply H.2.1 ⟨0,by omega⟩
  rw [word_index]
  simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem c36 {n:Nat} (hn:4≤n) (q:Fin 4)
    (H:Admissible (word (6,q,rLast n))) :
    ∃ a:Fin 9,word (6,q,rLast n)=rep n a := by
  have L:=H.1
  rw [word_index] at L
  have qE:q=3:=by
    fin_cases q <;> simp [seed,r2,r1,rLast,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega,
      show n+(n-2)-(n+1)=n-3 by omega,show n+(n-1)-(n+1)=n-2 by omega,show n+n-(n+1)=n-1 by omega,
      show n-3≠n-2 by omega,show n-3≠n-1 by omega,show n-3≠n by omega,show n-2≠n-1 by omega,
      show n-2≠n by omega,show n-1≠n by omega,show n-1≠n-2 by omega,show ¬n+(n-2)<n+1 by omega,show ¬n+(n-1)<n+1 by omega,show ¬n+n<n+1 by omega] at L ⊢
  subst q

  refine ⟨8,?_⟩
  funext i
  rw [word_index]
  have hi:=i.isLt
  by_cases H0:i.val=0 <;> by_cases H1:i.val=1 <;> by_cases H2:i.val=2 <;> by_cases HL:i.val=n <;>
    by_cases HP:i.val=n-1 <;> by_cases HT:i.val=n-2
  all_goals (try omega)
  all_goals simp [rep,seed,r2,r1,rLast,H0,H1,H2,HL,HP,HT,show n≠0 by omega,show n≠n-1 by omega,show n≠n-2 by omega]
  all_goals (try split_ifs) <;> (try omega) <;> (try simp_all) <;> (try omega) <;> rfl


theorem classify {n:Nat} (hn:4≤n) (s:State n) (hs:s∈QuaternarySevenCore.core n) (H:Admissible s) :
    ∃ a:Fin 9,s=rep n a := by
  obtain ⟨⟨g,q,r⟩,rfl⟩:=(QuaternarySevenCore.mem_core _).1 hs
  have E:=before_plateau hn g q r H
  have hr:=r.isLt
  by_cases h0:r.val=0
  · have R:r=0:=Fin.ext h0
    subst r
    fin_cases g

    · exact c00 hn q H

    · exact c01 hn q H

    · exact c02 hn q H

    · exact c03 hn q H

    · exact c04 hn q H

    · exact c05 hn q H

    · exact c06 hn q H

  · by_cases h2:r.val=n-2
    · have R:r=r2 n hn:=Fin.ext h2
      subst r
      fin_cases g

      · exact c10 hn q H

      · exact c11 hn q H

      · exact c12 hn q H

      · exact c13 hn q H

      · exact c14 hn q H

      · exact c15 hn q H

      · exact c16 hn q H

    · by_cases h1:r.val=n-1
      · have R:r=r1 n hn:=Fin.ext h1
        subst r
        fin_cases g

        · exact c20 hn q H

        · exact c21 hn q H

        · exact c22 hn q H

        · exact c23 hn q H

        · exact c24 hn q H

        · exact c25 hn q H

        · exact c26 hn q H

      · have R:r=rLast n:=Fin.ext (by change r.val=n;rcases E with E|E <;> omega)
        subst r
        fin_cases g

        · exact c30 hn q H

        · exact c31 hn q H

        · exact c32 hn q H

        · exact c33 hn q H

        · exact c34 hn q H

        · exact c35 hn q H

        · exact c36 hn q H

end QuaternaryCoreClassify
#print axioms QuaternaryCoreClassify.classify
