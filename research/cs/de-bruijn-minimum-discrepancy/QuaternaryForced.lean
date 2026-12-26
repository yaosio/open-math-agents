import QuaternaryRegister

namespace QuaternaryForced
open Equiv Equiv.Perm QuaternaryRegister
set_option maxHeartbeats 0

def BinaryRep {n:Nat} (s:State n) : Prop :=
  (∀ i,s i=0∨s i=1) ∧ s (Fin.last n)=0 ∧ ∃ i,s i=1

theorem translate_add {n:Nat} (s:State n) (a b:Fin 4) :
    translateQ (translateQ s a) b=translateQ s (a+b) := by
  funext i; simp [translateQ,add_assoc]

theorem F_translate {n:Nat} (s:State n) (q:Fin 4) :
    F n (translateQ s q)=translateQ (F n s) q := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,translateQ,head,add_assoc,add_comm,add_left_comm]

theorem pow_translateQ {n:Nat} (s:State n) (t:Nat) :
    (F n^((n+1)*t)) s=translateQ s (⟨t%4,Nat.mod_lt _ (by decide)⟩:Fin 4) := by
  induction t with
  | zero => simp; funext i; simp [translateQ]
  | succ t ih =>
    rw [Nat.mul_succ,pow_add,mul_apply]
    -- use power multiplication in the opposite order
    rw [show (F n^((n+1)*t)) ((F n^(n+1)) s) = (F n^(n+1)) ((F n^((n+1)*t)) s) by
      rw [←mul_apply,←mul_apply,←pow_add,←pow_add,Nat.add_comm]]
    rw [ih,pow_translate,translate_add]
    congr 1
    apply Fin.ext
    simp [Fin.val_add,Nat.add_mod_mod]

theorem pow_form {n:Nat} (s:State n) (t:Nat) :
    (F n^t) s=translateQ ((F n^(t%(n+1))) s) (⟨(t/(n+1))%4,Nat.mod_lt _ (by decide)⟩:Fin 4) := by
  conv_lhs => rw [←Nat.mod_add_div t (n+1),pow_add,mul_apply]
  rw [show (F n^(t%(n+1))) ((F n^((n+1)*(t/(n+1)))) s) =
    (F n^((n+1)*(t/(n+1)))) ((F n^(t%(n+1))) s) by
    rw [←mul_apply,←mul_apply,←pow_add,←pow_add,Nat.add_comm]]
  exact pow_translateQ _ _

theorem binary_unique_shift {n:Nat} {s t:State n} (hs:BinaryRep s) (ht:BinaryRep t)
    (r:Nat) (hr:r<n+1) (q:Fin 4)
    (H:t=translateQ ((F n^r) s) q) : s=t := by
  have J:t (Fin.last n)=0:=ht.2.1
  by_cases hr0:r=0
  · subst r
    rw [H] at J
    simp [translateQ,hs.2.1] at J
    rw [H,J]
    funext i; simp [translateQ]
  · have hr1:r>0:=by omega
    have K:=J
    rw [H,translateQ,pow_index s r (by omega)] at K
    simp [show ¬ n+r<n+1 by omega,show n+r-(n+1)=r-1 by omega] at K
    let z:Fin (n+1):=⟨r-1,by omega⟩
    have Hz:=hs.1 z
    change s z+1+q=0 at K
    have HQ:q=2∨q=3:=by
      rcases Hz with Hz|Hz <;> rw [Hz] at K <;> fin_cases q <;> simp_all
    let i:Fin (n+1):=⟨n-r,by omega⟩
    have L:t i=s (Fin.last n)+q:=by
      rw [H,translateQ,pow_index s r (by omega)]
      simp [i,show n-r+r=n by omega,show n<n+1 by omega,Fin.last]
    rw [hs.2.1,zero_add] at L
    have V:=ht.1 i
    rw [L] at V
    rcases HQ with h|h <;> rw [h] at V <;> simp at V

theorem binary_unique {n:Nat} {s t:State n} (hs:BinaryRep s) (ht:BinaryRep t)
    (h:(F n).SameCycle s t) : s=t := by
  obtain ⟨r,hr⟩:=h.exists_nat_pow_eq
  exact binary_unique_shift hs ht (r%(n+1)) (Nat.mod_lt _ (by omega)) _ (hr.symm.trans (pow_form s r))


theorem pure_one {n:Nat} : (F n).SameCycle (root n) (fun _=>1) := by
  have H:=translate_cycle (root n) 1
  have E:translateQ (root n) 1=(fun _=>1):=by funext i;simp [translateQ,root]
  rwa [E] at H

theorem backward_binary {n:Nat} (s:State n) (hs:∀ i,s i=0∨s i=1)
    (h:s (Fin.last n)=1) : ∀ i,(F n).symm s i=0∨(F n).symm s i=1 := by
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · change s (Fin.last n)-1=0∨s (Fin.last n)-1=1
    simp [h]
  · exact hs j.castSucc

theorem backward_zero {n:Nat} (s:State n) (i:Fin n) (h:s i.castSucc=0) :
    (F n).symm s i.succ=0 := h

theorem find_rep_from_zero {n:Nat} (N:Nat) (s:State n) (i:Fin (n+1))
    (hs:∀ i,s i=0∨s i=1) (hz:s i=0)
    (hr:¬(F n).SameCycle s (root n)) (hN:n-i.val=N) :
    ∃ t,(F n).SameCycle s t ∧ BinaryRep t := by
  induction N generalizing s i with
  | zero =>
    have hi:=i.isLt
    have E:i=Fin.last n:=Fin.ext (by simp;omega)
    subst i
    refine ⟨s,SameCycle.rfl,hs,hz,?_⟩
    by_contra! hn
    have E:s=root n:=by
      funext j
      rcases hs j with h|h
      · exact h
      · exact False.elim (hn j h)
    exact hr (E ▸ SameCycle.rfl)
  | succ N ih =>
    rcases hs (Fin.last n) with h0|h1
    · refine ⟨s,SameCycle.rfl,hs,h0,?_⟩
      by_contra! hn
      have E:s=root n:=by
        funext j
        rcases hs j with h|h
        · exact h
        · exact False.elim (hn j h)
      exact hr (E ▸ SameCycle.rfl)
    · let t:State n:=(F n).symm s
      have rel:(F n).SameCycle s t := by
        have H:(F n).SameCycle t ((F n^1) t):=SameCycle.rfl.pow_right
        have E:(F n^1) t=s:=by simp [t]
        rw [E] at H
        exact H.symm
      have ht:∀ j,t j=0∨t j=1:=backward_binary s hs h1
      have hR:¬(F n).SameCycle t (root n):=fun h=>hr (rel.trans h)
      let j:Fin n:=⟨i.val,by omega⟩
      have ez:t j.succ=0:=backward_zero s j (by exact hz)
      have hn:n-j.succ.val=N:=by simp [j];omega
      obtain ⟨u,hu,hrep⟩:=ih t j.succ ht ez hR hn
      exact ⟨u,rel.trans hu,hrep⟩

theorem find_rep {n:Nat} (s:State n) (hs:∀ i,s i=0∨s i=1)
    (hr:¬(F n).SameCycle s (root n)) :
    ∃ t,(F n).SameCycle s t ∧ BinaryRep t := by
  have hx:∃ i,s i=0:=by
    by_contra! hn
    have E:s=(fun _=>1):=by funext i;exact (hs i).resolve_left (hn i)
    rw [E] at hr
    exact hr (pure_one.symm)
  obtain ⟨i,hi⟩:=hx
  exact find_rep_from_zero (n-i.val) s i hs hi hr rfl

end QuaternaryForced
#print axioms QuaternaryForced.binary_unique
#print axioms QuaternaryForced.find_rep
