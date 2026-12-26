import QuaternaryRegister
import SmallWords

namespace QuaternaryFinal
open Equiv Equiv.Perm QuaternaryRegister N2Block

noncomputable def partner {n:Nat} (d:State n→Fin 4) (x:State n) : State n :=
  changeHead x (d x-(head x+1))

def Valid {n:Nat} (p:Perm (State n)) (d:State n→Fin 4) (x:State n) : Prop :=
  (p x=F n x ∧ d (p x)=d x) ∨
  (p x=F n (partner d x) ∧ d (p x)=head x+1)

structure Inv {n:Nat} (p:Perm (State n)) (d:State n→Fin 4) : Prop where
  cycle : p.IsCycleOn (↑(Finset.univ:Finset (State n)):Set (State n))
  valid : ∀ s,Valid p d s
  pure_ne : ∀ a,d (fun _=>a)≠a
  pair01 : ∀ s,(∀ i,s i=0∨s i=1) → ¬(d s=0∨d s=1)
  pair12 : ∀ s,(∀ i,s i=1∨s i=2) → ¬(d s=1∨d s=2)

def hist {n:Nat} (s:State n) (a:Fin 4) : Int := ∑ i, if s i=a then 1 else 0

def pot {n:Nat} (d:State n→Fin 4) (s:State n) (a:Fin 4) : Int :=
  hist s a + if d s=a then 1 else 0

theorem hist_append {n:Nat} (s:State n) (b a:Fin 4) :
    hist (append s b) a=hist s a-(if head s=a then 1 else 0)+(if b=a then 1 else 0) := by
  unfold head hist
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  simp only [append,Fin.snoc_castSucc,Fin.snoc_last]
  rw [add_comm (if s 0=a then (1:Int) else 0) _,add_sub_cancel_right]

theorem hist_bound {n:Nat} (s:State n) (a:Fin 4) : 0≤hist s a ∧ hist s a≤n+1 := by
  unfold hist
  refine ⟨Finset.sum_nonneg (fun i _=>by split <;> omega),?_⟩
  calc
    _ ≤ ∑ _i:Fin (n+1), (1:Int) := Finset.sum_le_sum (fun i _=>by split <;> omega)
    _ = _ := by simp

theorem hist_top {n:Nat} (s:State n) (a:Fin 4) (h:hist s a=n+1) : s=fun _=>a := by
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

theorem pot_bound {n:Nat} {p:Perm (State n)} {d:State n→Fin 4}
    (I:Inv p d) (s:State n) (a:Fin 4) :
    0≤pot d s a ∧ pot d s a≤n+1 := by
  obtain ⟨lo,hi⟩:=hist_bound s a
  by_cases h:hist s a=n+1
  · have E:=hist_top s a h
    have hne:d s≠a:=by rw [E];exact I.pure_ne a
    simp [pot,hne,lo,hi]
  · unfold pot
    split <;> omega

theorem valid_append {n:Nat} {p:Perm (State n)} {d:State n→Fin 4} {s:State n}
    (h:Valid p d s) :
    p s=append s (head s+1) ∨ p s=append s (d s) := by
  rcases h with h|h
  · exact Or.inl h.1
  · exact Or.inr (h.1.trans (append_choice s (d s)).symm)

theorem pot_step {n:Nat} {p:Perm (State n)} {d:State n→Fin 4} {s:State n}
    (h:Valid p d s) (a:Fin 4) :
    pot d s a-pot d (p s) a = (if head s=a then 1 else 0)-(if head s+1=a then 1 else 0) := by
  unfold pot
  rcases h with h|h
  · rw [h.2,h.1,F_apply,hist_append]
    ring
  · have E:p s=append s (d s):=h.1.trans (append_choice s (d s)).symm
    rw [h.2,E,hist_append]
    ring

theorem shift {n:Nat} {p:Perm (State n)} {d:State n→Fin 4}
    (I:Inv p d) (s:State n) (i:Fin n) :
    p s i.castSucc=s i.succ := by
  rcases valid_append (I.valid s) with H|H <;> rw [H] <;> simp [append]

theorem iter_shift {n:Nat} {p:Perm (State n)} {d:State n→Fin 4}
    (I:Inv p d) (s:State n) (t:Nat) (i:Fin (n+1))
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

noncomputable def word {n:Nat} (p:Perm (State n)) (i:Nat) : Fin 4 :=
  head ((p^i) (root n))

theorem word_at {n:Nat} {p:Perm (State n)} {d:State n→Fin 4}
    (I:Inv p d) (s:Nat) (t:Fin (n+1)) :
    word p (s+t.val)=((p^s) (root n)) t := by
  unfold word head
  rw [Nat.add_comm,pow_add,mul_apply,iter_shift I _ t.val 0 (by simpa using t.isLt)]
  apply congrArg ((p^s) (root n))
  apply Fin.ext
  simp

theorem debruijn {n:Nat} {p:Perm (State n)} {d:State n→Fin 4}
    (I:Inv p d) : IsDeBruijn (n+1) 4 (word p) := by
  have hc:(Finset.univ : Finset (State n)).card=4^(n+1) := by simp [State,Fintype.card_fun]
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

theorem occ_diff {n:Nat} {p:Perm (State n)} {d:State n→Fin 4}
    (I:Inv p d) (s L:Nat) (a:Fin 4) :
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


theorem pair_hist_bound {n:Nat} (s:State n) (a b:Fin 4) (hne:a≠b) :
    0≤hist s a+hist s b ∧ hist s a+hist s b≤n+1 := by
  have H:hist s a+hist s b=∑ i,if s i=a∨s i=b then (1:Int) else 0:=by
    unfold hist
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases ha:s i=a <;> by_cases hb:s i=b <;> simp [ha,hb] at * <;> aesop
  rw [H]
  refine ⟨Finset.sum_nonneg (fun i _=>by split<;>omega),?_⟩
  calc
    _≤∑ _i:Fin (n+1),(1:Int):=Finset.sum_le_sum (fun i _=>by split<;>omega)
    _=_:=by simp

theorem pair_hist_top {n:Nat} (s:State n) (a b:Fin 4) (hne:a≠b)
    (ht:hist s a+hist s b=n+1) : ∀ i,s i=a∨s i=b := by
  have H:hist s a+hist s b=∑ i,if s i=a∨s i=b then (1:Int) else 0:=by
    unfold hist
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases ha:s i=a <;> by_cases hb:s i=b <;> simp [ha,hb] at * <;> aesop
  intro i
  by_contra! h
  have Hcard : ((Finset.univ.filter (fun j:Fin (n+1)=>s j=a∨s j=b)).card:Int)=n+1 := by rw [H] at ht;simpa using ht
  have Hsub : (Finset.univ.filter (fun j:Fin (n+1)=>s j=a∨s j=b))⊆Finset.univ.erase i := by
    intro j hj
    simp at hj
    exact Finset.mem_erase.mpr ⟨fun he=>by subst j;exact hj.elim h.1 h.2,Finset.mem_univ _⟩
  have Hle:=Finset.card_le_card Hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)] at Hle
  simp at Hle
  omega

theorem pair_pot_bound {n:Nat} {p:Perm (State n)} {d:State n→Fin 4}
    (I:Inv p d) (s:State n) (a b:Fin 4) (hne:a≠b)
    (safe:(∀ i,s i=a∨s i=b) → ¬(d s=a∨d s=b)) :
    0≤pot d s a+pot d s b ∧ pot d s a+pot d s b≤n+1 := by
  obtain ⟨lo,hi⟩:=pair_hist_bound s a b hne
  by_cases h:hist s a+hist s b=n+1
  · have hs:=safe (pair_hist_top s a b hne h)
    push_neg at hs
    simp [pot,hs.1,hs.2,lo,hi]
  · unfold pot
    by_cases ha:d s=a <;> by_cases hb:d s=b <;> simp [ha,hb] at * <;> omega

theorem bound {n:Nat} {p:Perm (State n)} {d:State n→Fin 4}
    (I:Inv p d) (s L:Nat) (a b:Fin 4) :
    occ (word p) a s L≤occ (word p) b s L+n+1 := by
  have H0:=occ_diff I s L 0
  have H1:=occ_diff I s L 1
  have H2:=occ_diff I s L 2
  have H3:=occ_diff I s L 3
  change (occ (word p) 0 s L:Int)-occ (word p) 3 s L=_ at H0
  change (occ (word p) 1 s L:Int)-occ (word p) 0 s L=_ at H1
  change (occ (word p) 2 s L:Int)-occ (word p) 1 s L=_ at H2
  change (occ (word p) 3 s L:Int)-occ (word p) 2 s L=_ at H3
  let u:State n:=(p^s) (root n)
  let v:State n:=(p^(s+L)) (root n)
  have A0:=pot_bound I u 0
  have A1:=pot_bound I u 1
  have A2:=pot_bound I u 2
  have A3:=pot_bound I u 3
  have B0:=pot_bound I v 0
  have B1:=pot_bound I v 1
  have B2:=pot_bound I v 2
  have B3:=pot_bound I v 3
  have C01:=pair_pot_bound I u 0 1 (by decide) (I.pair01 u)
  have D01:=pair_pot_bound I v 0 1 (by decide) (I.pair01 v)
  have C12:=pair_pot_bound I u 1 2 (by decide) (I.pair12 u)
  have D12:=pair_pot_bound I v 1 2 (by decide) (I.pair12 v)
  dsimp [u,v] at A0 A1 A2 A3 B0 B1 B2 B3 C01 D01 C12 D12
  fin_cases a <;> fin_cases b
  all_goals first | change occ (word p) 0 s L≤occ (word p) 0 s L+n+1 | change occ (word p) 0 s L≤occ (word p) 1 s L+n+1 | change occ (word p) 0 s L≤occ (word p) 2 s L+n+1 | change occ (word p) 0 s L≤occ (word p) 3 s L+n+1 | change occ (word p) 1 s L≤occ (word p) 0 s L+n+1 | change occ (word p) 1 s L≤occ (word p) 1 s L+n+1 | change occ (word p) 1 s L≤occ (word p) 2 s L+n+1 | change occ (word p) 1 s L≤occ (word p) 3 s L+n+1 | change occ (word p) 2 s L≤occ (word p) 0 s L+n+1 | change occ (word p) 2 s L≤occ (word p) 1 s L+n+1 | change occ (word p) 2 s L≤occ (word p) 2 s L+n+1 | change occ (word p) 2 s L≤occ (word p) 3 s L+n+1 | change occ (word p) 3 s L≤occ (word p) 0 s L+n+1 | change occ (word p) 3 s L≤occ (word p) 1 s L+n+1 | change occ (word p) 3 s L≤occ (word p) 2 s L+n+1 | change occ (word p) 3 s L≤occ (word p) 3 s L+n+1
  all_goals omega

theorem theorem_of_cycle {n:Nat} {p:Perm (State n)} {d:State n→Fin 4} (I:Inv p d) :
    ∃ w:Nat→Fin 4, IsDeBruijn (n+1) 4 w ∧
      ∀ s L (a b:Fin 4), L≤4^(n+1) → occ w a s L≤occ w b s L+n+1 :=
  ⟨word p,debruijn I,fun s L a b _=>bound I s L a b⟩

end QuaternaryFinal
#print axioms QuaternaryFinal.theorem_of_cycle
