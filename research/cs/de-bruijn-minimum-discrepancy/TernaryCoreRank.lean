import TernaryCoreEval

namespace TernaryCoreRank
open Equiv Equiv.Perm TernaryRegister TernaryCoreIndex TernaryCoreStep TernaryCoreEval
set_option maxRecDepth 10000
set_option maxHeartbeats 0

-- Linear offsets measured from the initial switch (0,0,n-2).
def offsets (n:Nat) (g:Fin 4) (q:Fin 3) : List Int :=
  let N : Int := n+1
  match g.val,q.val with
  | 0,0 => [11*N+3,-N+3,5*N+4,2*N+4]
  | 0,1 => [3*N+4,3*N+4,6*N+5,6*N+5]
  | 0,2 => [7*N+5,7*N+5,N+3,N+3]
  | 1,0 => [2*N+4,2*N+4,2*N+4,5*N+4]
  | 1,1 => [9*N+4,9*N+4,9*N+4,9*N+4]
  | 1,2 => [10*N+4,10*N+4,10*N+4,N+4]
  | 2,0 => [5*N+4,5*N+4,8*N+5,5*N+5]
  | 2,1 => [6*N+5,6*N+5,3,3]
  | 2,2 => [N+3,N+3,4*N+4,4*N+4]
  | 3,0 => [8*N+5,8*N+5,-N+3,-N+3]
  | 3,1 => [3,3,3*N+4,3*N+4]
  | 3,2 => [4*N+4,4*N+4,7*N+5,7*N+5]
  | _,_ => []

def cat {n:Nat} (r:Fin (n+1)) : Nat :=
  if r.val < n-2 then 0 else if r.val=n-2 then 1 else if r.val=n-1 then 2 else 3

def rank {n:Nat} (x:Ix n) : Int := x.2.2.val+(offsets n x.1 x.2.1).getD (cat x.2.2) 0

theorem rank_bound {n:Nat} (hn:3 ≤ n) (x:Ix n) : 0 ≤ rank x ∧ rank x < 12*(n+1:Nat) := by
  rcases x with ⟨g,q,r⟩
  have hr:=r.isLt
  fin_cases g <;> fin_cases q <;> simp [rank,offsets,cat] <;> split_ifs <;> (try simp) <;> omega

theorem rank_anchor {n:Nat} (hn:3 ≤ n) : rank (0,0,r2 n hn)=0 := by
  simp [rank,offsets,cat,r2]
  (try split_ifs) <;> (try simp_all) <;> omega

@[simp] theorem rank_r2 {n:Nat} (hn:3≤n) (g:Fin 4) (q:Fin 3) :
    rank (g,q,r2 n hn) = (n-2:Nat)+(offsets n g q).getD 1 0 := by
  unfold rank
  have H:cat (r2 n hn)=1:=by simp [cat,r2]
  simp only [Prod.snd,Prod.fst,H]
  rfl
@[simp] theorem rank_r1 {n:Nat} (hn:3≤n) (g:Fin 4) (q:Fin 3) :
    rank (g,q,r1 n hn) = (n-1:Nat)+(offsets n g q).getD 2 0 := by
  unfold rank
  have H:cat (r1 n hn)=2:=by simp [cat,r1,show ¬ n-1<n-2 by omega,show n-1≠n-2 by omega]
  simp only [Prod.snd,Prod.fst,H]
  rfl
@[simp] theorem rank_last {n:Nat} (hn:3≤n) (g:Fin 4) (q:Fin 3) :
    rank (g,q,rLast n) = (n:Nat)+(offsets n g q).getD 3 0 := by
  unfold rank
  have H:cat (rLast n)=3:=by simp [cat,rLast,show ¬ n<n-2 by omega,show n≠n-2 by omega,show n≠n-1 by omega]
  simp only [Prod.snd,Prod.fst,H]
  rfl
@[simp] theorem rank_zero {n:Nat} (hn:3≤n) (g:Fin 4) (q:Fin 3) :
    rank (g,q,(0:Fin (n+1))) = (offsets n g q).getD 0 0 := by
  unfold rank
  have H:cat (0:Fin (n+1))=0:=by simp [cat,show 0<n-2 by omega]
  simp only [Prod.snd,Prod.fst,H,Fin.val_zero,Nat.cast_zero,zero_add]
@[simp] theorem tri0 : triG 0=3 := by decide
@[simp] theorem tri1 : triG 1=1 := by decide
@[simp] theorem tri2 : triG 2=0 := by decide
@[simp] theorem tri3 : triG 3=2 := by decide
@[simp] theorem q0 : (0:Fin 3)+1=1 := by decide
@[simp] theorem q1 : (1:Fin 3)+1=2 := by decide
@[simp] theorem q2 : (2:Fin 3)+1=0 := by decide

theorem rank_step {n:Nat} (hn:3 ≤ n) (x:Ix n) :
    rank (G n hn x)=if rank x=12*(n+1:Nat)-1 then 0 else rank x+1 := by
  rcases x with ⟨g,q,r⟩
  have hr:=r.isLt
  have h21:n-2+1=n-1:=by omega
  have h10:n-1+1=n:=by omega
  have h20:n-2≠n:=by omega
  have h10':n-1≠n:=by omega
  have h21':n-2≠n-1:=by omega
  have hn0:0<n-2:=by omega
  have hN:n-2<n-1:=by omega
  have cat2:cat (r2 n hn)=1:=by simp [cat,r2]
  have cat1:cat (r1 n hn)=2:=by simp [cat,r1,show ¬ n-1<n-2 by omega,show n-1≠n-2 by omega]
  have catL:cat (rLast n)=3:=by simp [cat,rLast,show ¬ n<n-2 by omega,show n≠n-2 by omega,show n≠n-1 by omega]
  have cat0:cat (0:Fin (n+1))=0:=by simp [cat,hn0]
  rw [G_eq]
  by_cases e2:r=r2 n hn
  · subst r
    rw [sigma_r2,next_r2]
    fin_cases g <;> fin_cases q <;>
      simp [rank_r2 hn,rank_r1 hn,offsets] <;> (try split_ifs) <;> omega
  · by_cases e1:r=r1 n hn
    · subst r
      rw [sigma_r1]
      fin_cases g <;> fin_cases q <;>
        simp [sig_r1,A0,A1,B0,C0,next_r1,next_last,rank_r1 hn,rank_last hn,rank_zero hn,offsets] <;>
        (try split_ifs) <;> omega
    · by_cases e0:r=rLast n
      · subst r
        rw [sigma_last]
        fin_cases g <;> fin_cases q <;>
          simp [sig_last,B1,C1,next_r1,next_last,rank_r1 hn,rank_last hn,rank_zero hn,offsets] <;>
          (try split_ifs) <;> omega
      · have hr2:r.val<n-2:=by
          have H0:r.val≠n:=fun he=>e0 (Fin.ext he)
          have H1:r.val≠n-1:=fun he=>e1 (Fin.ext he)
          have H2:r.val≠n-2:=fun he=>e2 (Fin.ext he)
          omega
        have HS:sigmaMap n hn (g,q,r)=(g,q,r):=by
          simp [sigmaMap,A0,A1,B0,B1,C0,C1,e2,e1,e0]
        rw [HS,next_early n hn g q r hr2]
        fin_cases g <;> fin_cases q <;>
          simp [rank,offsets,cat,hr2] <;>
          (try split_ifs) <;> (try simp) <;> omega

theorem G_cycle {n:Nat} (hn:3 ≤ n) : (G n hn).IsCycleOn (Set.univ:Set (Ix n)) := by
  let a : Ix n := (0,0,r2 n hn)
  have H : ∀ k:Nat,k<12*(n+1) → rank ((G n hn^k) a)=k := by
    intro k
    induction k with
    | zero => intro _; simp [a,rank_anchor hn]
    | succ k ih =>
      intro hk
      rw [pow_succ',mul_apply,rank_step hn,ih (by omega)]
      rw [if_neg (by omega)]
      omega
  let f : Fin (12*(n+1)) → Ix n := fun i=>(G n hn^i.val) a
  have hinj : Function.Injective f := by
    intro i j h
    have E:=congrArg rank h
    change rank ((G n hn^i.val) a)=rank ((G n hn^j.val) a) at E
    rw [H _ i.isLt,H _ j.isLt] at E
    exact Fin.ext (by omega)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj,by simp [Ix] ; omega⟩
  refine ⟨Set.bijOn_univ.mpr (G n hn).bijective,?_⟩
  intro x _ y _
  obtain ⟨i,hi⟩:=hbij.2 x
  obtain ⟨j,hj⟩:=hbij.2 y
  have Hx : (G n hn).SameCycle a x := hi ▸ SameCycle.rfl.pow_right
  have Hy : (G n hn).SameCycle a y := hj ▸ SameCycle.rfl.pow_right
  exact Hx.symm.trans Hy

end TernaryCoreRank
#print axioms TernaryCoreRank.G_cycle
