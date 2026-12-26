import TernaryBoundaryDirect

namespace TernaryBoundaryTable
open Equiv Equiv.Perm TernaryRegister TernaryDelta TernaryCoreIndex TernaryCoreStep TernaryCore TernaryBoundary TernaryBoundaryExclusion TernaryBoundaryDirect
open TernaryBoundaryAlgebra (r3 D2to0 D2to1 D3to0)
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem eligible_cycle {n:Nat} (hn:3≤n) {s t:State n}
    (h:(R n).SameCycle s t) (ht:Eligible hn t) : Eligible hn s := by
  obtain ⟨x,e,hx,hd,ho,H⟩:=ht
  exact ⟨x,e,hx,hd,ho,h.trans H⟩

theorem eligible_pow {n:Nat} (hn:3≤n) (s:State n) (k:Nat)
    (h:Eligible hn ((R n^k) s)) : Eligible hn s :=
  eligible_cycle hn SameCycle.rfl.pow_right h

theorem R_period {n:Nat} (s:State n) : (R n^(n+1)) s=s := by
  funext i
  rw [R_fin_index]
  simp

theorem rot_left_right {n:Nat} (s:State n) : (R n ^ n) ((R n^1) s)=s := by
  rw [←mul_apply,←pow_add,R_period]

theorem bulk2 {n:Nat} (hn:3≤n) (r:Fin (n+1)):
    (R n ^ n) (editAt (B 2 r 2) (r1 n hn) 1)=B 1 (r+1) 2 := by
  unfold B
  rw [edit_comm,show editAt (D n 2) (r1 n hn) 1=(R n^1) (D n 1) from D2to1 hn,
    rotate_edit_any,rot_left_right]
  congr 1
  have E:(⟨n%(n+1),Nat.mod_lt _ (by omega)⟩:Fin (n+1))= -(1:Fin (n+1)) := by
    apply Fin.ext
    change n%(n+1)=(-(1:Fin (n+1))).val
    rw [Nat.mod_eq_of_lt (by omega)]
    have H:=val_prev (by omega:0<n) (0:Fin (n+1))
    simpa using H.symm
  rw [E,sub_neg_eq_add]

def Case {n:Nat} (hn:3≤n) (g:Fin 4) (r:Fin (n+1)) (e:Fin 3) : Prop :=
    (∃ h:Fin 4,(R n).SameCycle (D n h) (B g r e)) ∨ Eligible hn (B g r e) ∨
      ∃ (t:Fin (n+1)) (b:Fin 3), Eligible hn (editAt (B g r e) t b)

theorem certificate {n:Nat} (hn:3≤n) : Certificate hn := by
  intro g r e he
  have hr:=r.isLt
  have h01 : e=1 ∨ e=2 := by fin_cases e <;> simp_all
  have hrCases:r.val≤n-3 ∨ r=r2 n hn ∨ r=r1 n hn ∨ r=rLast n := by
    by_cases h:r.val≤n-3
    · exact Or.inl h
    · right
      have h':r.val=n-2 ∨ r.val=n-1 ∨ r.val=n:=by omega
      rcases h' with h'|h'|h'
      · exact Or.inl (Fin.ext h')
      · exact Or.inr (Or.inl (Fin.ext h'))
      · exact Or.inr (Or.inr (Fin.ext h'))
  fin_cases g
  · change Case hn 0 r e
    unfold Case
    rcases hrCases with hrE|hr2|hr1|hrL
    · rcases h01 with he1|he2
      · subst e; exact Or.inr (Or.inl (direct0 hn r hrE))
      · subst e
        by_cases h:r=0
        · subst r; left; refine ⟨3,?_⟩
          rw [show B 0 0 2=(R n^(n-1)) (D n 3) from TernaryBoundaryAlgebra.tail_0_zero_2 hn]
          exact SameCycle.rfl.pow_right
        · right;right;refine ⟨r,2,?_⟩
          unfold B; rw [edit_same]
          exact direct0 hn r hrE
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨3,?_⟩;rw [show B 0 (r2 n hn) 1=(R n^0) (D n 3) from TernaryBoundaryAlgebra.tail_0_r2_1 hn];exact SameCycle.rfl.pow_right
      · left;refine ⟨2,?_⟩;rw [show B 0 (r2 n hn) 2=(R n^0) (D n 2) from TernaryBoundaryAlgebra.tail_0_r2_2 hn];exact SameCycle.rfl.pow_right
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨0,?_⟩;rw [show B 0 (r1 n hn) 1=(R n^1) (D n 0) from TernaryBoundaryAlgebra.tail_0_r1_1 hn];exact SameCycle.rfl.pow_right
      · left;refine ⟨1,?_⟩;rw [show B 0 (r1 n hn) 2=(R n^0) (D n 1) from TernaryBoundaryAlgebra.tail_0_r1_2 hn];exact SameCycle.rfl.pow_right
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨1,?_⟩;rw [show B 0 (rLast n) 1=(R n^n) (D n 1) from TernaryBoundaryAlgebra.tail_0_last_1 hn];exact SameCycle.rfl.pow_right
      · left;refine ⟨0,?_⟩;rw [show B 0 (rLast n) 2=(R n^n) (D n 0) from TernaryBoundaryAlgebra.tail_0_last_2 hn];exact SameCycle.rfl.pow_right
  · change Case hn 1 r e
    unfold Case
    rcases hrCases with hrE|hr2|hr1|hrL
    · exact Or.inr (Or.inl (direct1 hn r (by omega) e he))
    · subst r;exact Or.inr (Or.inl (direct1 hn _ le_rfl e he))
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨0,?_⟩;rw [show B 1 (r1 n hn) 1=(R n^0) (D n 0) from TernaryBoundaryAlgebra.tail_1_r1_1 hn];exact SameCycle.rfl.pow_right
      · left;refine ⟨0,?_⟩;rw [show B 1 (r1 n hn) 2=(R n^1) (D n 0) from TernaryBoundaryAlgebra.tail_1_r1_2 hn];exact SameCycle.rfl.pow_right
    · subst r;rcases h01 with h|h <;> subst e
      · exact Or.inr (Or.inl (direct1last hn))
      · left;refine ⟨2,?_⟩;rw [show B 1 (rLast n) 2=(R n^n) (D n 2) from TernaryBoundaryAlgebra.tail_1_last_2 hn];exact SameCycle.rfl.pow_right
  · change Case hn 2 r e
    unfold Case
    rcases hrCases with hrE|hr2|hr1|hrL
    · rcases h01 with h|h <;> subst e
      · right;right;refine ⟨r2 n hn,1,?_⟩
        unfold B;rw [edit_comm,show editAt (D n 2) (r2 n hn) 1=D n 0 from D2to0 hn]
        exact direct0 hn r hrE
      · right;right;refine ⟨r1 n hn,1,?_⟩
        apply eligible_pow hn _ n
        rw [bulk2 hn]
        exact direct1 hn (r+1) (by rw [val_next (by omega)]; split <;> omega) 2 (by decide)
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨0,?_⟩;rw [show B 2 (r2 n hn) 1=(R n^0) (D n 0) from TernaryBoundaryAlgebra.tail_2_r2_1 hn];exact SameCycle.rfl.pow_right
      · left;refine ⟨3,?_⟩;rw [show B 2 (r2 n hn) 2=(R n^0) (D n 3) from TernaryBoundaryAlgebra.tail_2_r2_2 hn];exact SameCycle.rfl.pow_right
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨1,?_⟩;rw [show B 2 (r1 n hn) 1=(R n^1) (D n 1) from TernaryBoundaryAlgebra.tail_2_r1_1 hn];exact SameCycle.rfl.pow_right
      · right;left;apply eligible_pow hn _ 0
        rw [show (R n^0) (B 2 (r1 n hn) 2)=B 1 (r2 n hn) 2 from TernaryBoundaryAlgebra.tail_2_r1_2 hn]
        exact direct1 hn _ le_rfl 2 (by decide)
    · subst r;rcases h01 with h|h <;> subst e
      · right;left;apply eligible_pow hn _ 1
        rw [show (R n^1) (B 2 (rLast n) 1)=B 1 (r3 n hn) 2 from TernaryBoundaryAlgebra.tail_2_last_1 hn]
        exact direct1 hn _ (by change n-3≤n-2;omega) 2 (by decide)
      · right;right;refine ⟨rLast n,2,?_⟩;apply eligible_pow hn _ 1
        rw [show (R n^1) (editAt (B 2 (rLast n) 2) (rLast n) 2)=B 1 (r3 n hn) 2 from TernaryBoundaryAlgebra.tail_2_last_2 hn]
        exact direct1 hn _ (by change n-3≤n-2;omega) 2 (by decide)
  · change Case hn 3 r e
    unfold Case
    rcases hrCases with hrE|hr2|hr1|hrL
    · rcases h01 with h|h <;> subst e
      · right;right;refine ⟨r2 n hn,2,?_⟩
        unfold B;rw [edit_comm,show editAt (D n 3) (r2 n hn) 2=D n 0 from D3to0 hn]
        exact direct0 hn r hrE
      · exact Or.inr (Or.inl (direct3early hn r hrE))
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨2,?_⟩;rw [show B 3 (r2 n hn) 1=(R n^0) (D n 2) from TernaryBoundaryAlgebra.tail_3_r2_1 hn];exact SameCycle.rfl.pow_right
      · left;refine ⟨0,?_⟩;rw [show B 3 (r2 n hn) 2=(R n^0) (D n 0) from TernaryBoundaryAlgebra.tail_3_r2_2 hn];exact SameCycle.rfl.pow_right
    · subst r;rcases h01 with h|h <;> subst e
      · left;refine ⟨0,?_⟩;rw [show B 3 (r1 n hn) 1=(R n^2) (D n 0) from TernaryBoundaryAlgebra.tail_3_r1_1 hn];exact SameCycle.rfl.pow_right
      · right;left;apply eligible_pow hn _ (n-1)
        rw [show (R n^(n-1)) (B 3 (r1 n hn) 2)=B 0 0 1 from TernaryBoundaryAlgebra.tail_3_r1_2 hn]
        exact direct0 hn 0 (by simp)
    · subst r;rcases h01 with h|h <;> subst e
      · right;left;apply eligible_pow hn _ 1
        rw [show (R n^1) (B 3 (rLast n) 1)=B 1 (r3 n hn) 1 from TernaryBoundaryAlgebra.tail_3_last_1 hn]
        exact direct1 hn _ (by change n-3≤n-2;omega) 1 (by decide)
      · exact Or.inr (Or.inl (direct3last hn))

end TernaryBoundaryTable
#print axioms TernaryBoundaryTable.certificate
