import QuaternarySevenCore
import QuaternaryEditReach
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace QuaternarySupport
open Equiv Equiv.Perm QuaternaryRegister QuaternaryGreedy QuaternaryExtension QuaternaryDelta QuaternaryEditReach QuaternarySevenIndex
open scoped BigOperators
set_option maxHeartbeats 0

def supp {n:Nat} (s:State n) : Finset (Fin (n+1)):=Finset.univ.filter (fun i=>s i≠0)

@[simp] theorem mem_supp {n:Nat} (s:State n) (i:Fin (n+1)) : i∈supp s↔s i≠0 := by simp [supp]

theorem delta_cyclic {n:Nat} (hn:0<n) (s:State n) (i:Fin (n+1)) :
    delta s i=s (i-1)-s i-(if i=0 then 1 else 0) := by
  have E:(i-1).val=if i.val=0 then n else i.val-1:=val_prev hn i
  unfold delta
  by_cases H:i.val=0
  · have H':i=0:=Fin.ext H
    subst i
    have J:((0:Fin (n+1))-1)=Fin.last n:=Fin.ext (by simpa using E)
    simp [J]
  · rw [dif_neg H,if_neg (fun h=>H (congrArg Fin.val h))]
    have J:i-1=⟨i.val-1,by have hi:=i.isLt;omega⟩:=Fin.ext (by rw [E,if_neg H])
    rw [J,sub_zero]

theorem delta_sum {n:Nat} (hn:0<n) (s:State n) : ∑ i,delta s i = (3:Fin 4) := by
  have E:(∑ i:Fin (n+1),s (i-1))=∑ i:Fin (n+1),s i:=by
    exact Equiv.sum_comp (Equiv.subRight 1) s
  simp only [delta_cyclic hn,Finset.sum_sub_distrib,E,sub_self,zero_sub]
  have H:(∑ i:Fin (n+1),if i=0 then (1:Fin 4) else 0)=1:=by simp
  rw [H];decide

theorem support_nonempty {n:Nat} (hn:0<n) (s:State n) : (supp (delta s)).Nonempty := by
  by_contra! H
  have E:supp (delta s)=∅:=H
  have K:∀ i,delta s i=0:=by
    intro i
    by_contra N
    have C:= (mem_supp _ _).2 N
    rw [E] at C;simp at C
  have T:=delta_sum hn s
  simp [K] at T

theorem delta_edit {n:Nat} (hn:0<n) (s:State n) (r:Fin (n+1)) (e:Fin 4):
    delta (changeAt s r e)=editAt (delta s) r e := by
  apply (R n^r.val).injective
  rw [←delta_rotate hn,change_rotate,delta_change hn,delta_rotate hn,edit_rotate]

theorem supp_rotate_card {n:Nat} (s:State n) (r:Nat) :
    (supp ((R n^r) s)).card=(supp s).card := by
  classical
  let k:Fin (n+1):=⟨r%(n+1),Nat.mod_lt _ (by omega)⟩
  apply Finset.card_bij (fun i _=>i+k)
  · intro i hi
    rw [mem_supp,R_fin_index] at hi
    exact (mem_supp _ _).2 hi
  · intro i hi j hj E
    exact add_right_cancel E
  · intro j hj
    refine ⟨j-k,?_,by abel⟩
    rw [mem_supp,R_fin_index]
    change s (j-k+k)≠0
    simpa using (mem_supp _ _).1 hj

theorem core_support_le {n:Nat} (hn:4≤n) {s:State n} (hs:s∈QuaternarySevenCore.core n) :
    (supp (delta s)).card≤4 := by
  obtain ⟨x,rfl⟩:=(QuaternarySevenCore.mem_core _).1 hs
  rw [delta_word hn,supp_rotate_card]
  have H:supp (D n x.1) ⊆ ({0,r2 n hn,r1 n hn,rLast n}:Finset (Fin (n+1))) := by
    intro i hi
    by_contra! H
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at H
    have A:i.val≠0:=fun E=>H.1 (Fin.ext E)
    have B:i.val≠n-2:=fun E=>H.2.1 (Fin.ext E)
    have C:i.val≠n-1:=fun E=>H.2.2.1 (Fin.ext E)
    have E:i.val≠n:=fun E=>H.2.2.2 (Fin.ext E)
    have J:D n x.1 i=0:=by simp [D,A,B,C,E]
    exact (mem_supp _ _).1 hi J
  apply (Finset.card_le_card H).trans
  have A:=Finset.card_insert_le (0:Fin (n+1)) ({r2 n hn,r1 n hn,rLast n}:Finset (Fin (n+1)))
  have B:=Finset.card_insert_le (r2 n hn) ({r1 n hn,rLast n}:Finset (Fin (n+1)))
  have C:=Finset.card_insert_le (r1 n hn) ({rLast n}:Finset (Fin (n+1)))
  simp only [Finset.card_singleton] at C
  omega

theorem support_edit_mono {n:Nat} (hn:0<n) (s:State n) (i:Fin (n+1)) (e:Fin 4)
    (h1:s i-e≠0) (h2:s (i+1)+e≠0) :
    supp s ⊆ supp (editAt s i e) := by
  intro j hj
  rw [mem_supp,editAt]
  split
  · rename_i H;subst j;exact h1
  · split
    · rename_i H;subst j;exact h2
    · exact (mem_supp _ _).1 hj

theorem succ_ne {n:Nat} (hn:0<n) (i:Fin (n+1)) : i+1≠i := by
  intro H
  have E:((1:Fin (n+1)))=0:=by exact add_left_cancel (H.trans (add_zero i).symm)
  have J:=congrArg Fin.val E
  simp [Fin.val_one,Nat.mod_eq_of_lt (show 1<n+1 by omega)] at J

theorem support_edit_inc {n:Nat} (hn:0<n) (s:State n) (i:Fin (n+1)) (e:Fin 4)
    (hs:s i=0) (h1:s i-e≠0) (h2:s (i+1)+e≠0) :
    (supp s).card<(supp (editAt s i e)).card := by
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨support_edit_mono hn s i e h1 h2,fun H=>by
    have hi:i∈supp (editAt s i e):=by simpa [mem_supp,editAt] using h1
    rw [←H,mem_supp] at hi
    exact hi hs⟩

theorem two_good (a b:Fin 4) : ∃ e:Fin 4,a-e≠0∧b+e≠0 := by
  fin_cases a <;> fin_cases b <;> decide

theorem three_avoid (a b c:Fin 4) : ∃ e:Fin 4,e≠a∧e≠b∧e≠c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

end QuaternarySupport
#print axioms QuaternarySupport.core_support_le
#print axioms QuaternarySupport.delta_edit
