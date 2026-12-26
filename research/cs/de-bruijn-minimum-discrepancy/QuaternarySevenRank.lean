import QuaternarySevenStep
namespace QuaternarySevenRank
open Equiv Equiv.Perm QuaternaryRegister QuaternarySevenIndex QuaternarySevenStep
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def offsets (n:Nat) (g:Fin 7) (q:Fin 4):List Int :=
  let N:Int:=n+1
  match g.val,q.val with
  | 0,0 => [0,0,0,0,0]
  | 0,1 => [1*N+(0),1*N+(0),1*N+(0),1*N+(0),5*N+(1)]
  | 0,2 => [6*N+(1),6*N+(1),6*N+(1),2*N+(1),26*N+(-1)]
  | 0,3 => [23*N+(-1),23*N+(-1),23*N+(-1),23*N+(-1),27*N+(0)]
  | 1,0 => [4*N+(1),4*N+(1),4*N+(1),4*N+(1),20*N+(-2)]
  | 1,1 => [21*N+(-2),17*N+(-2),17*N+(-2),17*N+(-2),1*N+(0)]
  | 1,2 => [2*N+(0),10*N+(0),10*N+(0),10*N+(0),2*N+(1)]
  | 1,3 => [3*N+(1),3*N+(1),3*N+(1),3*N+(1),3*N+(1)]
  | 2,0 => [24*N+(-1),24*N+(-1),24*N+(-1),24*N+(-1),4*N+(1)]
  | 2,1 => [5*N+(1),5*N+(1),5*N+(1),5*N+(1),17*N+(-2)]
  | 2,2 => [18*N+(-2),18*N+(-2),18*N+(-2),18*N+(-2),18*N+(-2)]
  | 2,3 => [19*N+(-2),19*N+(-2),19*N+(-2),19*N+(-2),23*N+(-1)]
  | 3,0 => [20*N+(-2),20*N+(-2),20*N+(-2),20*N+(-2),24*N+(-1)]
  | 3,1 => [25*N+(-1),25*N+(-1),25*N+(-1),25*N+(-1),25*N+(-1)]
  | 3,2 => [26*N+(-1),26*N+(-1),26*N+(-1),26*N+(-1),10*N+(0)]
  | 3,3 => [27*N+(0),27*N+(0),27*N+(0),27*N+(0),19*N+(-2)]
  | 4,0 => [12*N+(-1),12*N+(-1),12*N+(-1),12*N+(-1),12*N+(-1)]
  | 4,1 => [13*N+(-1),13*N+(-1),13*N+(-1),21*N+(-1),21*N+(-1)]
  | 4,2 => [22*N+(-1),22*N+(-1),22*N+(-1),22*N+(-1),22*N+(-1)]
  | 4,3 => [27*N+(-1),11*N+(-1),11*N+(-1),11*N+(-1),11*N+(-1)]
  | 5,0 => [8*N+(1),8*N+(1),8*N+(1),8*N+(1),8*N+(1)]
  | 5,1 => [9*N+(1),9*N+(1),9*N+(1),9*N+(1),9*N+(1)]
  | 5,2 => [2*N+(1),2*N+(1),2*N+(1),6*N+(1),6*N+(1)]
  | 5,3 => [7*N+(1),7*N+(1),7*N+(1),7*N+(1),7*N+(1)]
  | 6,0 => [16*N+(-1),16*N+(-1),16*N+(-1),16*N+(-1),16*N+(-1)]
  | 6,1 => [21*N+(-1),21*N+(-1),21*N+(-1),13*N+(-1),13*N+(-1)]
  | 6,2 => [14*N+(-1),14*N+(-1),14*N+(-1),14*N+(-1),14*N+(-1)]
  | 6,3 => [15*N+(-1),15*N+(-1),15*N+(-1),15*N+(-1),15*N+(-1)]
  | _,_ => []
def cat {n:Nat} (r:Fin (n+1)):Nat :=
  if r.val=0 then 0 else if r.val<n-2 then 1 else if r.val=n-2 then 2 else if r.val=n-1 then 3 else 4
def rank {n:Nat} (x:Ix n):Int := x.2.2.val+(offsets n x.1 x.2.1).getD (cat x.2.2) 0

theorem rank_bound {n:Nat} (hn:4≤n) (x:Ix n):0≤rank x ∧ rank x<28*(n+1:Nat):=by
  rcases x with ⟨g,q,r⟩
  have hr:=r.isLt
  fin_cases g <;> fin_cases q <;> simp [rank,offsets,cat] <;> split_ifs <;> (try simp) <;> omega
theorem rank_anchor {n:Nat} (hn:4≤n):rank (0,0,(0:Fin (n+1)))=0:=by simp [rank,offsets,cat]

theorem rank_r2 {n:Nat} (hn:4≤n) (g:Fin 7)(q:Fin 4):
    rank (g,q,r2 n hn)=(n-2:Nat)+(offsets n g q).getD 2 0:=by
  unfold rank
  have H:cat (r2 n hn)=2:=by simp [cat,r2,show n-2≠0 by omega]
  simp only [Prod.snd,Prod.fst,H];rfl
theorem rank_r1 {n:Nat} (hn:4≤n) (g:Fin 7)(q:Fin 4):
    rank (g,q,r1 n hn)=(n-1:Nat)+(offsets n g q).getD 3 0:=by
  unfold rank
  have H:cat (r1 n hn)=3:=by simp [cat,r1,show n-1≠0 by omega,show ¬n-1<n-2 by omega,show n-1≠n-2 by omega]
  simp only [Prod.snd,Prod.fst,H];rfl
theorem rank_last {n:Nat} (hn:4≤n) (g:Fin 7)(q:Fin 4):
    rank (g,q,rLast n)=(n:Nat)+(offsets n g q).getD 4 0:=by
  unfold rank
  have H:cat (rLast n)=4:=by simp [cat,rLast,show n≠0 by omega,show ¬n<n-2 by omega,show n≠n-2 by omega,show n≠n-1 by omega]
  simp only [Prod.snd,Prod.fst,H];rfl
theorem rank_zero {n:Nat} (hn:4≤n) (g:Fin 7)(q:Fin 4):
    rank (g,q,(0:Fin (n+1)))=(offsets n g q).getD 0 0:=by simp [rank,cat]
theorem rank_early {n:Nat} (hn:4≤n) (g:Fin 7)(q:Fin 4)(r:Fin (n+1))
    (h:0<r.val) (hr:r.val<n-2):
    rank (g,q,r) = r.val+(offsets n g q).getD 1 0 := by
  simp [rank,cat,show r.val≠0 by omega,hr]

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
theorem rank_one {n:Nat} (hn:4≤n) (g:Fin 7)(q:Fin 4):
    rank (g,q,(1:Fin (n+1)))=1+(offsets n g q).getD 1 0:=by
  have E:(1:Fin (n+1)).val=1:=by change 1%(n+1)=1;exact Nat.mod_eq_of_lt (by omega)
  rw [rank_early hn g q _ (by omega) (by omega),E];rfl

-- Evaluation of tri on the small finite color index.
theorem tri_eval (g:Fin 7)(q:Fin 4):
    tri q g = (if q=0 then (if g=1 then 2 else if g=2 then 3 else if g=3 then 1 else g)
      else if q=1 then (if g=0 then 1 else if g=1 then 2 else if g=2 then 0 else g)
      else if q=2 then (if g=0 then 1 else if g=1 then 3 else if g=3 then 0 else g)
      else (if g=0 then 2 else if g=2 then 3 else if g=3 then 0 else g)):=by fin_cases g <;> fin_cases q <;> decide

theorem rank_step {n:Nat} (hn:4≤n) (x:Ix n):
    rank (G n hn x)=if rank x=28*(n+1:Nat)-1 then 0 else rank x+1:=by
  rcases x with ⟨g,q,r⟩
  have hr:=r.isLt
  rw [G_eq]
  by_cases h0:r=0
  · subst r
    rw [sigma_zero]
    fin_cases g <;> fin_cases q <;>
      simp [sig_zero,EC,EF,EJ,next_zero hn,next_last,rank_zero hn,rank_one hn,rank_last hn,offsets] <;>
      (try split_ifs) <;> omega
  · by_cases h1:r=r1 n hn
    · subst r
      rw [sigma_r1,tri_eval,next_r1 hn]
      fin_cases g <;> fin_cases q <;>
        simp [rank_r1 hn,rank_last hn,offsets] <;> (try split_ifs) <;> omega
    · by_cases h2:r=r2 n hn
      · subst r
        rw [sigma_r2]
        fin_cases g <;> fin_cases q <;>
          simp [sig_r2,EG,EH,EK,EL,next_r2 hn,rank_r1 hn,rank_r2 hn,offsets] <;>
          (try split_ifs) <;> omega
      · by_cases hL:r=rLast n
        · subst r
          rw [sigma_last]
          fin_cases g <;> fin_cases q <;>
            simp [sig_last,EA,EB,ED,EE,EI,next_last,next_zero hn,rank_zero hn,rank_one hn,rank_last hn,offsets] <;>
            (try split_ifs) <;> omega
        · rw [sigma_early hn g q r h0 h1 h2 hL]
          have he:r.val<n-2:=by
            have H0:r.val≠n:=fun he=>hL (Fin.ext he)
            have H1:r.val≠n-1:=fun he=>h1 (Fin.ext he)
            have H2:r.val≠n-2:=fun he=>h2 (Fin.ext he)
            omega
          have hp:0<r.val:=by have H:r.val≠0:=fun he=>h0 (Fin.ext he);omega
          have E:next (g,q,r)=(g,q,⟨r.val+1,by omega⟩):=by simp [next,show r.val≠n by omega]
          rw [E,rank_early hn g q r hp he]
          by_cases hh:r.val+1=n-2
          · have J:(⟨r.val+1,by omega⟩:Fin (n+1))=r2 n hn:=Fin.ext hh
            rw [J,rank_r2 hn]
            fin_cases g <;> fin_cases q <;> simp [offsets] <;> (try split_ifs) <;> omega
          · rw [rank_early hn g q _ (by change 0<r.val+1;omega) (by change r.val+1<n-2;omega)]
            dsimp
            fin_cases g <;> fin_cases q <;> simp [offsets] <;> (try split_ifs) <;> omega

theorem G_cycle {n:Nat} (hn:4≤n) : (G n hn).IsCycleOn (Set.univ:Set (Ix n)) := by
  let a:Ix n := (0,0,0)
  have H:∀ k:Nat,k<28*(n+1) → rank ((G n hn^k) a)=k:=by
    intro k
    induction k with
    | zero=>intro _;simp [a,rank_anchor hn]
    | succ k ih=>
      intro hk
      rw [pow_succ',mul_apply,rank_step hn,ih (by omega)]
      rw [if_neg (by omega)]
      omega
  let f:Fin (28*(n+1))→Ix n:=fun i=>(G n hn^i.val) a
  have hinj:Function.Injective f:=by
    intro i j h
    have E:=congrArg rank h
    change rank ((G n hn^i.val) a)=rank ((G n hn^j.val) a) at E
    rw [H _ i.isLt,H _ j.isLt] at E
    exact Fin.ext (by omega)
  have hbij:Function.Bijective f:=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj,by simp [Ix];omega⟩
  refine ⟨Set.bijOn_univ.mpr (G n hn).bijective,?_⟩
  intro x _ y _
  obtain ⟨i,hi⟩:=hbij.2 x
  obtain ⟨j,hj⟩:=hbij.2 y
  have Hx:(G n hn).SameCycle a x:=hi ▸ SameCycle.rfl.pow_right
  have Hy:(G n hn).SameCycle a y:=hj ▸ SameCycle.rfl.pow_right
  exact Hx.symm.trans Hy
end QuaternarySevenRank
#print axioms QuaternarySevenRank.G_cycle
