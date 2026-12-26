import BinaryRegister
import N2Block
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

namespace BinaryFinal
open Equiv Equiv.Perm BinaryRegister BinaryGreedy N2Block

theorem shift {n:Nat} {p:Perm (State n)} {d:State n→Bool}
    (I:Inv (data n) Finset.univ p d) (s:State n) (i:Fin n) :
    p s i.castSucc=s i.succ := by
  rcases I.arc s with H|H
  · change p s=F n s at H
    rw [H]; simp [append]
  · change p s=F n (T n s) at H
    rw [H]; simp [append,T]

theorem iter_shift {n:Nat} {p:Perm (State n)} {d:State n→Bool}
    (I:Inv (data n) Finset.univ p d) (s:State n) (t:Nat) (i:Fin (n+1))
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
      _ = s ⟨i.val+(t+1),hi⟩ := by
        apply congrArg s
        apply Fin.ext
        simp [j]
        omega

def bit (b:Bool) : Fin 2 := if b then 1 else 0

theorem bit_inj : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp [bit] at h ⊢

noncomputable def word {n:Nat} (p:Perm (State n)) (i:Nat) : Fin 2 :=
  bit (((p^i) (root n)) 0)

theorem word_at {n:Nat} {p:Perm (State n)} {d:State n→Bool} (I:Inv (data n) Finset.univ p d)
    (s:Nat) (t:Fin (n+1)) : word p (s+t.val)=bit (((p^s) (root n)) t) := by
  unfold word
  rw [Nat.add_comm,pow_add,mul_apply,iter_shift I _ t.val 0 (by simpa using t.isLt)]
  apply congrArg bit
  apply congrArg ((p^s) (root n))
  apply Fin.ext
  simp

theorem card_state (n:Nat) : Fintype.card (State n)=2^(n+1) := by simp [State,Fintype.card_fun]

theorem debruijn {n:Nat} {p:Perm (State n)} {d:State n→Bool} (I:Inv (data n) Finset.univ p d) :
    IsDeBruijn (n+1) 2 (word p) := by
  have hc:(Finset.univ : Finset (State n)).card=2^(n+1) := by simp [card_state]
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
      exact bit_inj h
    have M: i ≡ j [MOD (Finset.univ : Finset (State n)).card] := (I.cycle.pow_apply_eq_pow_apply hm).1 E
    rw [hc] at M
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using M

theorem occ_diff {n:Nat} {p:Perm (State n)} {d:State n→Bool} (I:Inv (data n) Finset.univ p d)
    (s L:Nat) : (occ (word p) 0 s L:Int)-(occ (word p) 1 s L:Int)=
      pot (data n) d ((p^(s+L)) (root n))-pot (data n) d ((p^s) (root n)) := by
  induction L with
  | zero => simp [occ_zero]
  | succ L ih =>
    rw [occ_succ,occ_succ,show s+(L+1)=(s+L)+1 by omega,pow_succ',mul_apply,I.increment]
    change (↑(occ (word p) 0 s L + if word p (s+L)=0 then 1 else 0):Int) -
        ↑(occ (word p) 1 s L + if word p (s+L)=1 then 1 else 0) =
      pot (data n) d ((p^(s+L)) (root n)) + (if ((p^(s+L)) (root n)) 0 then -1 else 1)
        - pot (data n) d ((p^s) (root n))
    by_cases h:((p^(s+L)) (root n)) 0=true
    · simp [word,bit,h]; omega
    · have hf:((p^(s+L)) (root n)) 0=false:=Bool.eq_false_iff.mpr h
      simp [word,bit,hf]; omega

theorem bound {n:Nat} {p:Perm (State n)} {d:State n→Bool} (I:Inv (data n) Finset.univ p d)
    (s L:Nat) (a b:Fin 2) : occ (word p) a s L≤occ (word p) b s L+n+1 := by
  have H:=occ_diff I s L
  have H1:=potential_bound I ((p^(s+L)) (root n))
  have H2:=potential_bound I ((p^s) (root n))
  change 0≤pot (data n) d ((p^(s+L)) (root n)) ∧ pot (data n) d ((p^(s+L)) (root n))≤ (n+1:Nat) at H1
  change 0≤pot (data n) d ((p^s) (root n)) ∧ pot (data n) d ((p^s) (root n))≤ (n+1:Nat) at H2
  have hc (x:Fin 2):x=0∨x=1 := by
    by_cases h:x.val=0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by have hx:=x.isLt;omega))
  rcases hc a with rfl|rfl <;> rcases hc b with rfl|rfl <;> omega

theorem H1 : ∀ n:Nat, 2≤n →
    ∃ w:Nat→Fin 2, IsDeBruijn n 2 w ∧
      ∀ s L (a b:Fin 2), L≤2^n → occ w a s L≤occ w b s L+n := by
  intro N hN
  obtain ⟨n,rfl⟩:∃ n,N=n+1 := ⟨N-1,by omega⟩
  obtain ⟨p,d,I⟩:=BinaryGreedy.all (data n)
  refine ⟨word p,debruijn I,?_⟩
  intro s L a b _
  simpa [Nat.add_assoc] using bound I s L a b

end BinaryFinal
#print axioms BinaryFinal.H1
