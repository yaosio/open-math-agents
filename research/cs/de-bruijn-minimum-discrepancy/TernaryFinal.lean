import TernaryGreedy
import SmallWords

namespace TernaryFinal
open Equiv Equiv.Perm TernaryRegister TernaryGreedy N2Block

def hist {n:Nat} (s:State n) (a:Fin 3) : Int := ∑ i, if s i=a then 1 else 0

def pot {n:Nat} (d:State n→Fin 3) (s:State n) (a:Fin 3) : Int :=
  hist s a + if d s=a then 1 else 0

theorem hist_append {n:Nat} (s:State n) (b a:Fin 3) :
    hist (append s b) a=hist s a-(if head s=a then 1 else 0)+(if b=a then 1 else 0) := by
  unfold head hist
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  simp only [append,Fin.snoc_castSucc,Fin.snoc_last]
  rw [add_comm (if s 0=a then (1:Int) else 0) _,add_sub_cancel_right]

theorem hist_bound {n:Nat} (s:State n) (a:Fin 3) : 0≤hist s a ∧ hist s a≤n+1 := by
  unfold hist
  refine ⟨Finset.sum_nonneg (fun i _=>by split <;> omega),?_⟩
  calc
    _ ≤ ∑ _i:Fin (n+1), (1:Int) := Finset.sum_le_sum (fun i _=>by split <;> omega)
    _ = _ := by simp

theorem hist_top {n:Nat} (s:State n) (a:Fin 3) (h:hist s a=n+1) : s=fun _=>a := by
  funext i
  by_contra! hno
  have Hcard : ((Finset.univ.filter (fun j:Fin (n+1)=>s j=a)).card:Int)=n+1 := by simpa [hist] using h
  have Hsub : (Finset.univ.filter (fun j:Fin (n+1)=>s j=a))⊆Finset.univ.erase i := by
    intro j hj
    simp at hj
    exact Finset.mem_erase.mpr ⟨fun he=>by subst j; exact hno hj,Finset.mem_univ _⟩
  have Hle:=Finset.card_le_card Hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)] at Hle
  simp at Hle
  omega

theorem pot_bound {n:Nat} {D:CoreSpec n} {p:Perm (State n)} {d:State n→Fin 3}
    (I:TernaryGreedy.Inv D Finset.univ p d) (s:State n) (a:Fin 3) :
    0≤pot d s a ∧ pot d s a≤n+1 := by
  obtain ⟨lo,hi⟩:=hist_bound s a
  by_cases h:hist s a=n+1
  · have E:=hist_top s a h
    have hne:d s≠a:=by rw [E,I.rootdepth _ (D.pure_mem a)];exact D.pure_ne a
    simp [pot,hne,lo,hi]
  · unfold pot
    split <;> omega

theorem valid_append {n:Nat} {p:Perm (State n)} {d:State n→Fin 3} {s:State n}
    (h:Valid p d s) :
    p s=append s (head s+1) ∨ p s=append s (d s) := by
  rcases h with h|h
  · exact Or.inl h.1
  · exact Or.inr (h.1.trans (append_choice s (d s)).symm)

theorem pot_step {n:Nat} {p:Perm (State n)} {d:State n→Fin 3} {s:State n}
    (h:Valid p d s) (a:Fin 3) :
    pot d s a-pot d (p s) a = (if head s=a then 1 else 0)-(if head s+1=a then 1 else 0) := by
  unfold pot
  rcases h with h|h
  · rw [h.2,h.1,F_apply,hist_append]
    ring
  · have E:p s=append s (d s):=h.1.trans (append_choice s (d s)).symm
    rw [h.2,E,hist_append]
    ring

theorem shift {n:Nat} {D:CoreSpec n} {p:Perm (State n)} {d:State n→Fin 3}
    (I:TernaryGreedy.Inv D Finset.univ p d) (s:State n) (i:Fin n) :
    p s i.castSucc=s i.succ := by
  rcases valid_append (I.valid s) with H|H <;> rw [H] <;> simp [append]

theorem iter_shift {n:Nat} {D:CoreSpec n} {p:Perm (State n)} {d:State n→Fin 3}
    (I:TernaryGreedy.Inv D Finset.univ p d) (s:State n) (t:Nat) (i:Fin (n+1))
    (hi:i.val+t<n+1) : (p^t) s i=s ⟨i.val+t,hi⟩ := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [pow_succ',mul_apply]
    have H:i.val<n:=by omega
    let j:Fin n:=⟨i.val,H⟩
    have E:j.castSucc=i:=Fin.ext rfl
    calc
      p ((p^t) s) i = p ((p^t) s) j.castSucc := congrArg (p ((p^t) s)) E.symm
      _ = (p^t) s j.succ := shift I _ _
      _ = s ⟨j.succ.val+t,by simp [j];omega⟩ := ih j.succ (by simp [j];omega)
      _ = s ⟨i.val+(t+1),hi⟩ := by apply congrArg s; apply Fin.ext; simp [j]; omega

noncomputable def word {n:Nat} (p:Perm (State n)) (i:Nat) : Fin 3 :=
  head ((p^i) (root n))

theorem word_at {n:Nat} {D:CoreSpec n} {p:Perm (State n)} {d:State n→Fin 3}
    (I:TernaryGreedy.Inv D Finset.univ p d) (s:Nat) (t:Fin (n+1)) :
    word p (s+t.val)=((p^s) (root n)) t := by
  unfold word head
  rw [Nat.add_comm,pow_add,mul_apply,iter_shift I _ t.val 0 (by simpa using t.isLt)]
  apply congrArg ((p^s) (root n))
  apply Fin.ext
  simp

theorem debruijn {n:Nat} {D:CoreSpec n} {p:Perm (State n)} {d:State n→Fin 3}
    (I:TernaryGreedy.Inv D Finset.univ p d) : IsDeBruijn (n+1) 3 (word p) := by
  have hc:(Finset.univ : Finset (State n)).card=3^(n+1) := by simp [State,Fintype.card_fun]
  have hm:root n∈(Finset.univ : Finset (State n)):=Finset.mem_univ _
  refine ⟨?_,?_⟩
  · intro i
    unfold word
    rw [pow_add,mul_apply,←hc,I.cycle.pow_card_apply hm]
  · intro i j hi hj H
    have E : (p^i) (root n)=(p^j) (root n) := by
      funext t
      have h:=H t.val t.isLt
      rw [word_at I i t,word_at I j t] at h
      exact h
    have M: i ≡ j [MOD (Finset.univ : Finset (State n)).card] := (I.cycle.pow_apply_eq_pow_apply hm).1 E
    rw [hc] at M
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using M

theorem occ_diff {n:Nat} {D:CoreSpec n} {p:Perm (State n)} {d:State n→Fin 3}
    (I:TernaryGreedy.Inv D Finset.univ p d) (s L:Nat) (a:Fin 3) :
    (occ (word p) a s L:Int)-(occ (word p) (a-1) s L:Int)=
      pot d ((p^s) (root n)) a-pot d ((p^(s+L)) (root n)) a := by
  induction L with
  | zero => simp [occ_zero]
  | succ L ih =>
    rw [occ_succ,occ_succ,show s+(L+1)=(s+L)+1 by omega,pow_succ',mul_apply]
    have H:=pot_step (I.valid ((p^(s+L)) (root n))) a
    have Hiff:head ((p^(s+L)) (root n))+1=a ↔ head ((p^(s+L)) (root n))=a-1 :=
      eq_sub_iff_add_eq.symm
    by_cases h1:head ((p^(s+L)) (root n))=a <;>
      by_cases h2:head ((p^(s+L)) (root n))=a-1 <;>
      simp [word,h1,h2,Hiff] at H ⊢ <;> omega

theorem bound {n:Nat} {D:CoreSpec n} {p:Perm (State n)} {d:State n→Fin 3}
    (I:TernaryGreedy.Inv D Finset.univ p d) (s L:Nat) (a b:Fin 3) :
    occ (word p) a s L≤occ (word p) b s L+n+1 := by
  have hc:∀ x y:Fin 3,x=y∨x-1=y∨y-1=x:=by decide
  rcases hc a b with rfl|H|H
  · omega
  · have H1:=pot_bound I ((p^s) (root n)) a
    have H2:=pot_bound I ((p^(s+L)) (root n)) a
    have E:=occ_diff I s L a
    rw [H] at E
    omega
  · have H1:=pot_bound I ((p^s) (root n)) b
    have H2:=pot_bound I ((p^(s+L)) (root n)) b
    have E:=occ_diff I s L b
    rw [H] at E
    omega

theorem theorem_of_core {n:Nat} (D:CoreSpec n) :
    ∃ w:Nat→Fin 3, IsDeBruijn (n+1) 3 w ∧
      ∀ s L (a b:Fin 3), L≤3^(n+1) → occ w a s L≤occ w b s L+n+1 := by
  obtain ⟨p,d,I⟩:=TernaryGreedy.all D
  exact ⟨word p,debruijn I,fun s L a b _=>bound I s L a b⟩

end TernaryFinal
#print axioms TernaryFinal.theorem_of_core
