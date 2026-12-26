import TernaryCoreIndex

namespace TernaryBoundaryExclusion
open Equiv Equiv.Perm TernaryRegister TernaryDelta TernaryCoreIndex
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def CoreDelta {n:Nat} (s:State n) : Prop :=
  ∃ g:Fin 4,(R n).SameCycle (D n g) s

theorem core_eval {n:Nat} {s:State n} (h:CoreDelta s) :
    ∃ (g:Fin 4) (r:Fin (n+1)),∀ i,s i=D n g (i+r) := by
  obtain ⟨g,h⟩:=h
  obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
  refine ⟨g,⟨k%(n+1),Nat.mod_lt _ (by omega)⟩,?_⟩
  intro i
  rw [←hk,R_fin_index]

theorem two_markers {n:Nat} (hn:3≤n) {s:State n} {i j:Fin (n+1)}
    (hi:marker s i) (hj:marker s j) (hne:i≠j) : ¬CoreDelta s := by
  intro H
  obtain ⟨g,r,h⟩:=core_eval H
  have hm:∀ t,marker s t → t+r=start n hn g := by
    intro t ht
    apply (marker_D hn g _).1
    unfold marker at *
    rw [←h,show t+r-1=(t-1)+r by abel,←h]
    exact ht
  exact hne (add_right_cancel ((hm i hi).trans (hm j hj).symm))

theorem bad_signature {n:Nat} (hn:3≤n) {s:State n} {i:Fin (n+1)}
    (hi:marker s i) (h1:s i=2) (h2:s (i+1)=2) : ¬CoreDelta s := by
  intro H
  obtain ⟨g,r,h⟩:=core_eval H
  have hm:i+r=start n hn g := by
    apply (marker_D hn g _).1
    unfold marker at *
    rw [←h,show i+r-1=(i-1)+r by abel,←h]
    exact hi
  rw [h,hm,D_start hn] at h1
  rw [h,show i+1+r=i+r+1 by abel,hm,D_next_start hn] at h2
  fin_cases g <;> simp_all

theorem four_positions {n:Nat} (hn:3≤n) {s:State n}
    (a b c d:Fin (n+1))
    (ha:s a≠0) (hb:s b≠0) (hc:s c≠0) (hd:s d≠0)
    (hab:a≠b) (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d) (hcd:c≠d) :
    ¬CoreDelta s := by
  intro H
  obtain ⟨g,r,h⟩:=core_eval H
  have HB:∀ i,s i≠0 → n-2≤(i+r).val:=by
    intro i hi
    rw [h,D_nonzero hn] at hi
    fin_cases g <;> simp [start,r2,r1,rLast] at hi <;> omega
  have hA:=HB a ha
  have hB:=HB b hb
  have hC:=HB c hc
  have hD:=HB d hd
  have ne:∀ i j:Fin (n+1),i≠j → (i+r).val≠(j+r).val:=by
    intro i j hE he
    exact hE (add_right_cancel (Fin.ext he))
  have nAB:=ne a b hab
  have nAC:=ne a c hac
  have nAD:=ne a d had
  have nBC:=ne b c hbc
  have nBD:=ne b d hbd
  have nCD:=ne c d hcd
  have la:=(a+r).isLt
  have lb:=(b+r).isLt
  have lc:=(c+r).isLt
  have ld:=(d+r).isLt
  omega

end TernaryBoundaryExclusion
