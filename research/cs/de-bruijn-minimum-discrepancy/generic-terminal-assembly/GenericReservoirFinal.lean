import GenericReservoirSafe
import N2Block
import Mathlib.Tactic
namespace GenericReservoirFinal
open Equiv Equiv.Perm GenericRegister GenericReservoirJoin GenericAssembly
  GenericReservoirSafe GenericReservoirStar N2Block
set_option maxHeartbeats 0

def root (n k:Nat):State n k:=fun _=>0

def pot {n k:Nat} (z:Buffer n k) (s:State n k) (a:Fin (k+1)):Int:=hist s a+z s a

theorem hist_append {n k:Nat} (s:State n k) (b a:Fin (k+1)):
    hist (append s b) a=hist s a-token a (head s)+token a b:=by
  unfold head hist token
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  simp only [append,Fin.snoc_castSucc,Fin.snoc_last]
  have H0:(if a=s 0 then (1:Int) else 0)=(if s 0=a then 1 else 0):=by
    by_cases H:a=s 0
    · simp [H]
    · simp [H,Ne.symm H]
  have Hb:(if a=b then (1:Int) else 0)=(if b=a then 1 else 0):=by
    by_cases H:a=b
    · simp [H]
    · simp [H,Ne.symm H]
  rw [H0,Hb]
  ring

theorem pot_step {n k:Nat} {p:Perm (State n k)} {z:Buffer n k} {s:State n k}
    (h:Valid p z s) (a:Fin (k+1)):
    pot z s a-pot z (p s) a=(if head s=a then 1 else 0)-(if head s+1=a then 1 else 0):=by
  obtain ⟨b,hb,H⟩:=h
  unfold pot
  rw [H a,hb,hist_append]
  unfold token
  simp only [eq_comm (a:=a)]
  ring

theorem shift {n k:Nat} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z) (s:State n k) (i:Fin n):
    p s i.castSucc=s i.succ:=by
  obtain ⟨b,H,_⟩:=I.valid s (Finset.mem_univ _)
  rw [H];simp [append]

theorem iter_shift {n k:Nat} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z) (s:State n k) (t:Nat) (i:Fin (n+1))
    (hi:i.val+t<n+1):(p^t) s i=s ⟨i.val+t,hi⟩:=by
  induction t generalizing i with
  | zero=>simp
  | succ t ih=>
    rw [pow_succ',mul_apply]
    have H:i.val<n:=by omega
    let j:Fin n:=⟨i.val,H⟩
    have E:j.castSucc=i:=Fin.ext rfl
    calc
      p ((p^t) s) i=p ((p^t) s) j.castSucc:=congrArg (p ((p^t) s)) E.symm
      _=(p^t) s j.succ:=shift I _ _
      _=s ⟨j.succ.val+t,by simp [j];omega⟩:=ih j.succ (by simp [j];omega)
      _=s ⟨i.val+(t+1),hi⟩:=by apply congrArg s;apply Fin.ext;simp [j];omega

noncomputable def word {n k:Nat} (p:Perm (State n k)) (i:Nat):Fin (k+1):=
  head ((p^i) (root n k))

theorem word_at {n k:Nat} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z) (s:Nat) (t:Fin (n+1)):
    word p (s+t.val)=((p^s) (root n k)) t:=by
  unfold word head
  rw [Nat.add_comm s t.val,pow_add,mul_apply,iter_shift I _ t.val 0 (by simpa using t.isLt)]
  apply congrArg ((p^s) (root n k));apply Fin.ext;simp

theorem debruijn {n k:Nat} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z):IsDeBruijn (n+1) (k+1) (word p):=by
  have hc:(Finset.univ:Finset (State n k)).card=(k+1)^(n+1):=by simp [State,Fintype.card_fun]
  have hm:root n k∈(Finset.univ:Finset (State n k)):=Finset.mem_univ _
  refine ⟨?_,?_⟩
  · intro i
    unfold word
    rw [pow_add,mul_apply,←hc,I.cycle.pow_card_apply hm]
  · intro i j hi hj H
    have E:(p^i) (root n k)=(p^j) (root n k):=by
      funext t
      have h:=H t.val t.isLt
      rw [word_at I i t,word_at I j t] at h
      exact h
    have M:i≡j [MOD (Finset.univ:Finset (State n k)).card]:=(I.cycle.pow_apply_eq_pow_apply hm).1 E
    rw [hc] at M
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using M

theorem occ_diff {n k:Nat} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z) (s L:Nat) (a:Fin (k+1)):
    (occ (word p) a s L:Int)-(occ (word p) (a-1) s L:Int)=
      pot z ((p^s) (root n k)) a-pot z ((p^(s+L)) (root n k)) a:=by
  induction L with
  | zero=>simp [occ_zero]
  | succ L ih=>
    rw [occ_succ,occ_succ,show s+(L+1)=(s+L)+1 by omega,pow_succ',mul_apply]
    have H:=pot_step (I.valid ((p^(s+L)) (root n k)) (Finset.mem_univ _)) a
    have Hiff:head ((p^(s+L)) (root n k))+1=a↔head ((p^(s+L)) (root n k))=a-1:=eq_sub_iff_add_eq.symm
    simp only [Hiff] at H
    change pot z ((p^(s+L)) (root n k)) a-pot z (p ((p^(s+L)) (root n k))) a=
      (if word p (s+L)=a then 1 else 0)-(if word p (s+L)=a-1 then 1 else 0) at H
    simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    omega

def offset {k:Nat} (a:Fin (k+1)) (j:Nat):Fin (k+1):=a+⟨j%(k+1),Nat.mod_lt _ (by omega)⟩

theorem offset_zero {k:Nat} (a:Fin (k+1)):offset a 0=a:=by simp [offset]
theorem offset_succ {k:Nat} (a:Fin (k+1)) (j:Nat):offset a (j+1)=offset a j+1:=by
  unfold offset;rw [add_assoc];congr 1;apply Fin.ext;simp [Fin.val_add,Nat.mod_add_mod]
theorem offset_pred {k:Nat} (a:Fin (k+1)) (j:Nat):offset a (j+1)-1=offset a j:=by rw [offset_succ,add_sub_cancel_right]

theorem occ_arc {n k:Nat} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z) (s L:Nat) (a:Fin (k+1)) (j:Nat):
    (occ (word p) (offset a j) s L:Int)-(occ (word p) a s L:Int)=
    (∑ i∈Finset.range j,pot z ((p^s) (root n k)) (offset a (i+1)))-
    (∑ i∈Finset.range j,pot z ((p^(s+L)) (root n k)) (offset a (i+1))) := by
  induction j with
  | zero=>simp [offset_zero]
  | succ j ih=>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have H:=occ_diff I s L (offset a (j+1))
    rw [offset_pred] at H
    linarith

theorem interval_image {k:Nat} (a:Fin (k+1)) (j:Nat) (hj:j≤k+1):
    (Finset.range j).image (offset a)=interval a j:=by
  classical
  ext b
  rw [Finset.mem_image,interval_mem]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simp only [Finset.mem_range] at hi
    unfold offset
    rw [show a+⟨i%(k+1),Nat.mod_lt _ (by omega)⟩-a=(⟨i%(k+1),Nat.mod_lt _ (by omega)⟩:Fin (k+1)) by abel]
    change i%(k+1)<j
    rwa [Nat.mod_eq_of_lt (by omega)]
  · intro h
    refine ⟨(b-a).val,Finset.mem_range.mpr h,?_⟩
    unfold offset
    have E:(⟨(b-a).val%(k+1),Nat.mod_lt _ (by omega)⟩:Fin (k+1))=b-a:=by
      apply Fin.ext;simp [Nat.mod_eq_of_lt (b-a).isLt]
    rw [E];abel

theorem offset_inj_on {k:Nat} (a:Fin (k+1)) (j:Nat) (hj:j≤k+1):
    Set.InjOn (offset a) (Finset.range j:Set Nat):=by
  intro i hi l hl H
  have Hi:i<j:=Finset.mem_range.mp hi
  have Hl:l<j:=Finset.mem_range.mp hl
  unfold offset at H
  have E:=congrArg Fin.val (add_left_cancel H)
  change i%(k+1)=l%(k+1) at E
  rwa [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at E

theorem occ_interval {n k:Nat} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z) (s L:Nat) (a:Fin (k+1)) (j:Nat) (hj:j≤k+1):
    (occ (word p) (offset a j) s L:Int)-(occ (word p) a s L:Int)=
    (∑ b∈interval (a+1) j,pot z ((p^s) (root n k)) b)-
    (∑ b∈interval (a+1) j,pot z ((p^(s+L)) (root n k)) b):=by
  rw [occ_arc I s L a j]
  have E:∀ i,offset a (i+1)=offset (a+1) i:=by
    intro i;rw [offset_succ];unfold offset;abel
  simp only [E]
  rw [←interval_image (a+1) j hj,Finset.sum_image (offset_inj_on _ _ hj),Finset.sum_image (offset_inj_on _ _ hj)]

theorem bound {n k:Nat} (hk:4≤k) {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe Finset.univ p z) (s L:Nat) (a b:Fin (k+1)):
    occ (word p) a s L≤occ (word p) b s L+n+1:=by
  let j:Nat:=(a-b).val
  have hj:j<k+1:=(a-b).isLt
  have E:offset b j=a:=by
    unfold offset
    have EE:(⟨j%(k+1),Nat.mod_lt _ (by omega)⟩:Fin (k+1))=a-b:=by
      apply Fin.ext;change j%(k+1)=j;exact Nat.mod_eq_of_lt hj
    rw [EE];abel
  by_cases J:j=0
  · rw [J,offset_zero] at E
    rw [←E];omega
  by_cases J1:j=1
  · have H:a-1=b:=by rw [←E,J1,offset_pred,offset_zero]
    have D:=occ_diff I s L a
    rw [H] at D
    have H1:pot z ((p^s) (root n k)) a≤n+1:=(I.safe _ (Finset.mem_univ _)).2.2.1 a|>.2
    have H2:0≤pot z ((p^(s+L)) (root n k)) a:=(I.safe _ (Finset.mem_univ _)).2.2.1 a|>.1
    omega
  by_cases J2:j=k
  · have H:b-1=a:=by
      have V:offset b k=b-1:=by
        have E0:offset b (k+1)=b:=by simp [offset]
        rw [offset_succ] at E0
        exact eq_sub_iff_add_eq.mpr E0
      rw [J2,V] at E;exact E
    have D:=occ_diff I s L b
    rw [H] at D
    have H1:0≤pot z ((p^s) (root n k)) b:=(I.safe _ (Finset.mem_univ _)).2.2.1 b|>.1
    have H2:pot z ((p^(s+L)) (root n k)) b≤n+1:=(I.safe _ (Finset.mem_univ _)).2.2.1 b|>.2
    omega
  have H:=occ_interval I s L b j hj.le
  rw [E] at H
  have P:=(I.safe ((p^s) (root n k)) (Finset.mem_univ _)).2.2.2 (b+1) j (by omega) (by omega)
  have Q:=(I.safe ((p^(s+L)) (root n k)) (Finset.mem_univ _)).2.2.2 (b+1) j (by omega) (by omega)
  change _≤∑ x∈interval (b+1) j,pot z ((p^s) (root n k)) x ∧ (∑ x∈interval (b+1) j,pot z ((p^s) (root n k)) x)≤_ at P
  change _≤∑ x∈interval (b+1) j,pot z ((p^(s+L)) (root n k)) x ∧ (∑ x∈interval (b+1) j,pot z ((p^(s+L)) (root n k)) x)≤_ at Q
  omega

/-- A single safe terminal subsystem on an arbitrary alphabet of at
    least five letters yields an optimal-discrepancy de Bruijn word
    for order greater than the alphabet size. -/
theorem terminal_implies_debruijn {n k:Nat} (hk:4≤k) (hn:k+1<n+1)
    {S:Finset (State n k)} {p:Perm (State n k)} {z:Buffer n k}
    (I:Inv Safe S p z):
    ∃ w:Nat→Fin (k+1),IsDeBruijn (n+1) (k+1) w ∧
      ∀ s L a b,occ w a s L≤occ w b s L+n+1:=by
  obtain ⟨q,z',J⟩:=finish (by omega) hn (free_safe hk) I
  exact ⟨word q,debruijn J,fun s L a b=>bound hk J s L a b⟩
end GenericReservoirFinal
#print axioms GenericReservoirFinal.terminal_implies_debruijn
