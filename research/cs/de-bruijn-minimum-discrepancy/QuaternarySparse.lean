import QuaternarySupport
namespace QuaternarySparse
open Equiv Equiv.Perm QuaternaryRegister QuaternaryGreedy QuaternaryExtension QuaternaryDelta QuaternaryEditReach QuaternarySupport QuaternarySevenIndex
open scoped BigOperators
set_option maxHeartbeats 0

theorem zero_window {n:Nat} (s:State n) (k:Nat) (H:k*(supp s).card<n+1):
    ∃ i:Fin (n+1),∀ a:Fin k,s (i+⟨a.val%(n+1),Nat.mod_lt _ (by omega)⟩)=0 := by
  classical
  let g:Fin (n+1)×Fin k→Fin (n+1):=fun x=>x.1-⟨x.2.val%(n+1),Nat.mod_lt _ (by omega)⟩
  let T:=((supp s)×ˢ(Finset.univ:Finset (Fin k))).image g
  have hT:T.card≤(supp s).card*k:=by
    apply Finset.card_image_le.trans
    simp
  have Hnot:¬(∀ i:Fin (n+1),i∈T):=by
    intro C
    have E:T=Finset.univ:=Finset.eq_univ_of_forall C
    rw [E,Finset.card_univ,Fintype.card_fin,Nat.mul_comm] at hT
    omega
  push_neg at Hnot
  obtain ⟨i,hi⟩:=Hnot
  refine ⟨i,?_⟩
  intro a
  by_contra Hne
  apply hi
  apply Finset.mem_image.mpr
  refine ⟨(i+⟨a.val%(n+1),Nat.mod_lt _ (by omega)⟩,a),?_,?_⟩
  · exact Finset.mem_product.mpr ⟨(mem_supp _ _).2 Hne,Finset.mem_univ _⟩
  · simp [g]

theorem two_zeros {n:Nat} (hn:8≤n) (s:State n) (H:(supp s).card≤4):
    ∃ i,s i=0∧s (i+1)=0 := by
  obtain ⟨i,h⟩:=zero_window s 2 (by omega)
  refine ⟨i,?_,?_⟩
  · simpa using h (0:Fin 2)
  · exact h (1:Fin 2)

theorem four_zeros {n:Nat} (hn:8≤n) (s:State n) (H:(supp s).card≤2):
    ∃ i,s (i-1)=0∧s i=0∧s (i+1)=0∧s (i+2)=0 := by
  obtain ⟨i,h⟩:=zero_window s 4 (by omega)
  refine ⟨i+1,?_,?_,?_,?_⟩
  · simpa using h (0:Fin 4)
  · exact h (1:Fin 4)
  · have E:i+1+1=i+2:=by rw [add_assoc];congr;apply Fin.ext;simp [Fin.val_add,Nat.mod_eq_of_lt (show 1<n+1 by omega),Nat.mod_eq_of_lt (show 2<n+1 by omega)]
    rw [E]
    exact h (2:Fin 4)
  · have E:i+1+2=i+3:=by rw [add_assoc];congr;apply Fin.ext;simp [Fin.val_add,Nat.mod_eq_of_lt (show 1<n+1 by omega),Nat.mod_eq_of_lt (show 2<n+1 by omega),Nat.mod_eq_of_lt (show 3<n+1 by omega)]
    rw [E]
    exact h (3:Fin 4)

theorem one_support_core {n:Nat} (hn:4≤n) {s:State n} (h:(supp (delta s)).card=1) :
    s∈QuaternarySevenCore.core n := by
  classical
  obtain ⟨i,hi⟩:=Finset.card_eq_one.mp h
  have Z:∀ j,j≠i→delta s j=0:=by
    intro j hj
    by_contra N
    have J: j∈supp (delta s):=(mem_supp _ _).2 N
    rw [hi,Finset.mem_singleton] at J
    exact hj J
  have H:delta s i=3:=by
    rw [←delta_sum (by omega:0<n) s]
    symm
    exact Finset.sum_eq_single i (fun j _ hj=>Z j hj) (fun H=>False.elim (H (Finset.mem_univ _)))
  have E:(R n^i.val) (delta s)=delta (seed n 0):=by
    rw [delta_seed n hn]
    funext j
    rw [R_fin_index]
    have K:(⟨i.val%(n+1),Nat.mod_lt _ (by omega)⟩:Fin (n+1))=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [K]
    by_cases J:j=0
    · subst j;simp [D,H]
    · have K:j+i≠i:=by intro E;exact J (add_right_cancel (E.trans (zero_add i).symm))
      rw [Z _ K]
      have V:j.val≠0:=fun H=>J (Fin.ext H)
      simp [D,V]
  have HC:(F n).SameCycle ((F n^i.val) s) (seed n 0):=by
    apply same_of_delta (by omega) (k:=0)
    rw [pow_zero,Equiv.Perm.one_apply,delta_rotate (by omega),E]
  have Hs:(F n).SameCycle s (seed n 0):=SameCycle.rfl.pow_right.trans HC
  have J:word (0,0,(0:Fin (n+1)))=seed n 0:=by funext j;simp [word,translateQ]
  have Hm:seed n 0∈QuaternarySevenCore.core n:=by rw [←J];exact QuaternarySevenCore.word_mem _
  exact (same_mem (QuaternarySevenCore.stable hn) Hs).2 Hm

def isolated {n:Nat} (s:State n) (i:Fin (n+1)) : Prop :=
  s (i-1)=0∧s i≠0∧s (i+1)≠0∧s (i+2)=0

theorem support_four_shape {n:Nat} (hn:4≤n) (g:Fin 7)
    (h:(supp (D n g)).card=4) :
    supp (D n g)=({0,r2 n hn,r1 n hn,rLast n}:Finset (Fin (n+1))) := by
  classical
  have H:supp (D n g) ⊆ ({0,r2 n hn,r1 n hn,rLast n}:Finset (Fin (n+1))) := by
    intro i hi
    by_contra! H
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at H
    have A:i.val≠0:=fun E=>H.1 (Fin.ext E)
    have B:i.val≠n-2:=fun E=>H.2.1 (Fin.ext E)
    have C:i.val≠n-1:=fun E=>H.2.2.1 (Fin.ext E)
    have E:i.val≠n:=fun E=>H.2.2.2 (Fin.ext E)
    have J:D n g i=0:=by simp [D,A,B,C,E]
    exact (mem_supp _ _).1 hi J
  apply Finset.eq_of_subset_of_card_le H
  have A:=Finset.card_insert_le (0:Fin (n+1)) ({r2 n hn,r1 n hn,rLast n}:Finset (Fin (n+1)))
  have B:=Finset.card_insert_le (r2 n hn) ({r1 n hn,rLast n}:Finset (Fin (n+1)))
  have C:=Finset.card_insert_le (r1 n hn) ({rLast n}:Finset (Fin (n+1)))
  simp only [Finset.card_singleton] at C
  omega

theorem support_four_not_isolated {n:Nat} (hn:4≤n) (g:Fin 7)
    (h:(supp (D n g)).card=4) (i:Fin (n+1)) : ¬isolated (D n g) i := by
  intro I
  have S:=support_four_shape hn g h
  have HI:i∈supp (D n g):=(mem_supp _ _).2 I.2.1
  rw [S] at HI
  simp only [Finset.mem_insert,Finset.mem_singleton] at HI
  have E0:(0:Fin (n+1))-1=rLast n:=by apply Fin.ext;rw [val_prev (by omega)];simp [rLast]
  have E1:r1 n hn-1=r2 n hn:=by apply Fin.ext;rw [val_prev (by omega)];simp [r1,r2,show n-1≠0 by omega];omega
  have E2:rLast n-1=r1 n hn:=by apply Fin.ext;rw [val_prev (by omega)];simp [r1,rLast,show n≠0 by omega]
  have E3:r2 n hn+2=rLast n:=by
    apply Fin.ext
    rw [Fin.val_add]
    simp [r2,rLast,Nat.mod_eq_of_lt (show 2<n+1 by omega),show n-2+2=n by omega,Nat.mod_eq_of_lt (show n<n+1 by omega)]
  rcases HI with H|H|H|H
  · subst i
    have J:rLast n∈supp (D n g):=by rw [S];simp
    exact (mem_supp _ _).1 J (E0 ▸ I.1)
  · subst i
    have J:rLast n∈supp (D n g):=by rw [S];simp
    exact (mem_supp _ _).1 J (E3 ▸ I.2.2.2)
  · subst i
    have J:r2 n hn∈supp (D n g):=by rw [S];simp
    exact (mem_supp _ _).1 J (E1 ▸ I.1)
  · subst i
    have J:r1 n hn∈supp (D n g):=by rw [S];simp
    exact (mem_supp _ _).1 J (E2 ▸ I.1)

theorem core_four_not_isolated {n:Nat} (hn:4≤n) {s:State n} (hs:s∈QuaternarySevenCore.core n)
    (h:(supp (delta s)).card=4) (i:Fin (n+1)) : ¬isolated (delta s) i := by
  obtain ⟨x,rfl⟩:=(QuaternarySevenCore.mem_core _).1 hs
  rw [delta_word hn,supp_rotate_card] at h
  rw [delta_word hn]
  intro I
  let t:Fin (n+1):=⟨x.2.2.val%(n+1),Nat.mod_lt _ (by omega)⟩
  have J:isolated (D n x.1) (i+t):=by
    unfold isolated at *
    simp only [R_fin_index] at I
    change D n x.1 (i-1+t)=0∧D n x.1 (i+t)≠0∧D n x.1 (i+1+t)≠0∧D n x.1 (i+2+t)=0 at I
    rw [show i-1+t=i+t-1 by abel,show i+1+t=i+t+1 by abel,show i+2+t=i+t+2 by abel] at I
    exact I
  exact support_four_not_isolated hn _ h _ J

end QuaternarySparse
#print axioms QuaternarySparse.one_support_core
#print axioms QuaternarySparse.core_four_not_isolated
