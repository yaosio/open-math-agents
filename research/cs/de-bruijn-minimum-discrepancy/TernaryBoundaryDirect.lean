import TernaryBoundary
import TernaryBoundaryAlgebra
import TernaryBoundaryExclusion

namespace TernaryBoundaryDirect
open Equiv Equiv.Perm TernaryRegister TernaryDelta TernaryCoreIndex TernaryCoreStep TernaryCore TernaryBoundary TernaryBoundaryExclusion
open TernaryBoundaryAlgebra (edit_index r3)
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem eligible_of {n:Nat} (hn:3≤n) (x:Ix n) (e:Fin 3)
    (hx:sigmaMap n hn x=x)
    (hd:depth x=head (word x)+e+1)
    (hout:¬CoreDelta (B x.1 x.2.2 e)) : Eligible hn (B x.1 x.2.2 e) := by
  refine ⟨x,e,hx,by rwa [head_change],?_,SameCycle.rfl⟩
  intro hc
  obtain ⟨y,hy⟩:=(mem_core _).1 hc
  have H:=congrArg delta hy
  rw [delta_word hn,delta_boundary hn] at H
  apply hout
  refine ⟨y.1,?_⟩
  have A:(R n).SameCycle (D n y.1) ((R n^y.2.2.val) (D n y.1)):=SameCycle.rfl.pow_right
  have C:(R n).SameCycle (B x.1 x.2.2 e) ((R n^x.2.2.val) (B x.1 x.2.2 e)):=SameCycle.rfl.pow_right
  rw [H] at A
  exact A.trans C.symm

-- Uniformly evaluate the sparse boundary arrays using only the indices.
theorem out0 {n:Nat} (hn:3≤n) (r:Fin (n+1)) (hr:r.val≤n-3) :
    ¬CoreDelta (B 0 r 1) := by
  by_cases hz:r.val=0
  · have E:r=0:=Fin.ext hz
    subst r
    apply bad_signature hn (i:=rLast n)
    · simp [marker,B,edit_index hn,D,rLast,val_prev (by omega:0<n),show n≠0 by omega,show n≠1 by omega,show n-1≠0 by omega,show n-1≠1 by omega,show n-1≠n by omega,show 0≠n by omega]
    · simp [B,edit_index hn,D,rLast,show n≠0 by omega,show n≠1 by omega,show 0≠n by omega]
    · simp [B,edit_index hn,D,rLast,val_next (by omega:0<n),show n≠0 by omega,show 0≠n by omega] <;> decide
  · apply two_markers hn (i:=r) (j:=rLast n)
    · simp [marker,B,edit_index hn,D,val_prev (by omega:0<n),show r.val≠n by omega,show r.val-1≠r.val by omega,show r.val-1≠r.val+1 by omega,show r.val-1≠n by omega,hz]
    · simp [marker,B,edit_index hn,D,rLast,val_prev (by omega:0<n),show n≠0 by omega,show r.val≠n by omega,show n≠r.val by omega,show n≠r.val+1 by omega,show n-1≠r.val by omega,show n-1≠r.val+1 by omega,show n-1≠n by omega]
    · intro H; have E:=congrArg Fin.val H; simp [rLast] at E; omega

theorem out1 {n:Nat} (hn:3≤n) (r:Fin (n+1)) (hr:r.val≤n-2) (e:Fin 3) (he:e≠0):
    ¬CoreDelta (B 1 r e) := by
  by_cases h:r.val=n-2
  · fin_cases e
    · exact False.elim (he rfl)
    · apply bad_signature hn (i:=r)
      · simp [marker,B,edit_index hn,D,val_prev (by omega:0<n),h,show n-2≠0 by omega,show n-2≠n by omega,show n-2≠n-1 by omega,show n-2-1≠n-2 by omega,show n-2-1≠n-2+1 by omega,show n-2-1≠n-1 by omega,show n-2-1≠n by omega]
      · simp [B,edit_index hn,D,h,show n-2≠n by omega,show n-2≠n-1 by omega] <;> decide
      · simp [B,edit_index hn,D,val_next (by omega:0<n),h,show n-2≠n by omega,show n-2+1≠n-2 by omega,show n-2+1=n-1 by omega,show n-1≠n-2 by omega]
    · apply two_markers hn (i:=r) (j:=rLast n)
      · simp [marker,B,edit_index hn,D,val_prev (by omega:0<n),h,show n-2≠0 by omega,show n-2≠n by omega,show n-2≠n-1 by omega,show n-2-1≠n-2 by omega,show n-2-1≠n-2+1 by omega,show n-2-1≠n-1 by omega,show n-2-1≠n by omega]
      · simp [marker,B,edit_index hn,D,rLast,val_prev (by omega:0<n),h,show n≠0 by omega,show n≠n-2 by omega,show n-2≠n by omega,show n≠n-2+1 by omega,show n-1≠n-2 by omega,show n-1=n-2+1 by omega]
      · intro H;have E:=congrArg Fin.val H;simp [rLast] at E;omega
  · have H:r.val<n-2:=by omega
    apply four_positions hn (a:=r) (b:=r+1) (c:=r1 n hn) (d:=rLast n)
    all_goals try { intro h'; have E:=congrArg Fin.val h'; simp [r1,rLast,val_next (by omega:0<n),show r.val≠n by omega] at E; omega }
    all_goals fin_cases e <;> simp_all [B,edit_index hn,D,r1,rLast,val_next (by omega:0<n),show r.val≠n by omega,show r.val≠n-1 by omega,show r.val+1≠r.val by omega,show r.val+1≠n-1 by omega,show r.val+1≠n by omega,show n-1≠r.val by omega,show n-1≠r.val+1 by omega,show n≠r.val by omega,show n≠r.val+1 by omega]
    all_goals (try simp only [Fin.ext_iff,Fin.val_last]) <;> omega

theorem out1last {n:Nat} (hn:3≤n) : ¬CoreDelta (B 1 (rLast n) 1) := by
  apply two_markers hn (i:=0) (j:=r1 n hn)
  all_goals simp [marker,B,edit_index hn,D,r1,rLast,val_prev (by omega:0<n),show n≠0 by omega,show n-1≠0 by omega,show n-1≠n by omega,show n-1-1≠n by omega,show n-1-1≠n-1 by omega,show n-1-1≠0 by omega,show 0≠n by omega,show 0≠n-1 by omega]
  all_goals (try intro H) <;> (try omega) <;> (try decide)

theorem out3early {n:Nat} (hn:3≤n) (r:Fin (n+1)) (hr:r.val≤n-3) :
    ¬CoreDelta (B 3 r 2) := by
  apply four_positions hn (a:=r) (b:=r2 n hn) (c:=r1 n hn) (d:=rLast n)
  all_goals try { intro h'; have E:=congrArg Fin.val h'; simp [r2,r1,rLast] at E; omega }
  all_goals simp [B,edit_index hn,D,r2,r1,rLast,show r.val≠n by omega,show r.val≠n-1 by omega,show r.val≠n-2 by omega,
    show n-2≠r.val by omega,show n-1≠r.val by omega,show n≠r.val by omega,
    show n-1≠r.val+1 by omega,show n≠r.val+1 by omega,show n-2≠n-1 by omega,
    show n-2≠n by omega,show n-1≠n by omega]
  all_goals (try split_ifs) <;> first | omega | decide

theorem out3last {n:Nat} (hn:3≤n) : ¬CoreDelta (B 3 (rLast n) 2) := by
  by_cases h:n=3
  · subst n
    apply bad_signature hn (i:=0) <;> (try unfold marker) <;> decide
  · apply two_markers hn (i:=0) (j:=r2 n hn)
    all_goals simp [marker,B,edit_index hn,D,r2,rLast,val_prev (by omega:0<n),show 0≠n by omega,show 0≠n-1 by omega,show 0≠n-2 by omega,show n-2≠0 by omega,show n-2≠n by omega,show n-2≠n-1 by omega,show n-2-1≠n by omega,show n-2-1≠n-2 by omega,show n-2-1≠n-1 by omega,show n-2-1≠0 by omega,show n≠n-1 by omega]
    all_goals (try simp only [Fin.ext_iff,Fin.val_zero]) <;> omega

theorem sigma_early {n:Nat} (hn:3≤n) (g:Fin 4) (q:Fin 3)
  (r:Fin (n+1)) (hr:r.val<n-2) : sigmaMap n hn (g,q,r)=(g,q,r) := by
  have E2:r≠r2 n hn:=by intro h;have E:=congrArg Fin.val h;change r.val=n-2 at E;omega
  have E1:r≠r1 n hn:=by intro h;have E:=congrArg Fin.val h;change r.val=n-1 at E;omega
  have EL:r≠rLast n:=by intro h;have E:=congrArg Fin.val h;change r.val=n at E;omega
  simp [sigmaMap,A0,A1,B0,B1,C0,C1,E2,E1,EL]

theorem direct0 {n:Nat} (hn:3≤n) (r:Fin (n+1)) (hr:r.val≤n-3) : Eligible hn (B 0 r 1) := by
  apply eligible_of hn (0,0,r) 1
  · exact sigma_early hn 0 0 r (by omega)
  · simp [depth,word_head,seed,show r.val≠n by omega,show r.val≤n-2 by omega]
  · exact out0 hn r hr

theorem direct1 {n:Nat} (hn:3≤n) (r:Fin (n+1)) (hr:r.val≤n-2) (e:Fin 3) (he:e≠0) : Eligible hn (B 1 r e) := by
  apply eligible_of hn (1,-e,r) e
  · by_cases h:r=r2 n hn
    · subst r
      rw [TernaryCoreEval.sigma_r2]
      rfl
    · have h':r.val<n-2:=by have H:r.val≠n-2:=fun he=>h (Fin.ext he);omega
      exact sigma_early hn 1 (-e) r h'
  · simp [depth,word_head,seed,show r.val≠n by omega,show r.val≠n-1 by omega]
  · exact out1 hn r hr e he

theorem direct1last {n:Nat} (hn:3≤n) : Eligible hn (B 1 (rLast n) 1) := by
  apply eligible_of hn (1,1,rLast n) 1
  · rw [TernaryCoreEval.sigma_last]
    simp [TernaryCoreEval.sig_last]
  · simp [depth,word_head,seed,rLast]
  · exact out1last hn

theorem direct3early {n:Nat} (hn:3≤n) (r:Fin (n+1)) (hr:r.val≤n-3) : Eligible hn (B 3 r 2) := by
  apply eligible_of hn (3,0,r) 2
  · exact sigma_early hn 3 0 r (by omega)
  · simp [depth,word_head,seed,show r.val≠n by omega,show r.val≠n-2 by omega,show r.val≤n-2 by omega]
  · exact out3early hn r hr

theorem direct3last {n:Nat} (hn:3≤n) : Eligible hn (B 3 (rLast n) 2) := by
  apply eligible_of hn (3,0,rLast n) 2
  · rw [TernaryCoreEval.sigma_last]
    simp [TernaryCoreEval.sig_last]
  · simp [depth,word_head,seed,rLast,show ¬n≤n-2 by omega]
  · exact out3last hn

end TernaryBoundaryDirect
