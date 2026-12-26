import Mathlib.Tactic
import GenericForcedPhase
namespace GenericRegister
open Equiv Equiv.Perm

abbrev State (n k:Nat):=Fin (n+1)→Fin (k+1)
def head {n k:Nat} (s:State n k):=s 0
def append {n k:Nat} (s:State n k) (b:Fin (k+1)):State n k :=
  Fin.snoc (fun i:Fin n=>s i.succ) b

def F (n k:Nat):Perm (State n k) where
  toFun s:=append s (head s+1)
  invFun s:=Fin.cons (s (Fin.last n)-1) (fun i:Fin n=>s i.castSucc)
  left_inv s:=by
    funext i;refine Fin.cases ?_ (fun j=>?_) i <;> simp [append,head]
  right_inv s:=by
    funext i;refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,head]

def translate {n k:Nat} (s:State n k) (d:Fin (k+1)):State n k:=fun i=>s i+d
@[simp] theorem F_apply {n k:Nat} (s:State n k):F n k s=append s (head s+1):=rfl

theorem append_index {n k:Nat} (s:State n k) (b:Fin (k+1)) (i:Fin (n+1)):
    append s b i=if h:i.val<n then s ⟨i.val+1,by omega⟩ else b:=by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [append]
  · simp [append,j.isLt];rfl

theorem pow_index {n k:Nat} (s:State n k) (t:Nat) (ht:t≤n+1) (i:Fin (n+1)):
    (F n k^t) s i =
      if h:i.val+t<n+1 then s ⟨i.val+t,h⟩ else s ⟨i.val+t-(n+1),by have hi:=i.isLt;omega⟩+1 := by
  induction t generalizing i with
  | zero=>simp [i.isLt]
  | succ t ih=>
    rw [pow_succ',mul_apply,F_apply,append_index]
    split
    · rename_i h
      rw [ih (by omega)]
      simp only [Fin.val_mk]
      by_cases H:i.val+(t+1)<n+1
      · rw [dif_pos (by omega : i.val+1+t<n+1),dif_pos H]
        congr 1;apply Fin.ext;simp;omega
      · rw [dif_neg (by omega : ¬i.val+1+t<n+1),dif_neg H]
        congr 2;apply Fin.ext;simp;omega
    · rename_i h
      have hi:i.val=n:=by have H:=i.isLt;omega
      simp only [head]
      rw [ih (by omega)]
      simp [show t<n+1 by omega,show ¬i.val+(t+1)<n+1 by omega]
      congr 2;omega

theorem pow_translate {n k:Nat} (s:State n k):(F n k^(n+1)) s=translate s 1:=by
  funext i
  rw [pow_index s (n+1) (by omega)]
  simp [translate,show ¬i.val+(n+1)<n+1 by omega]

theorem pow_blocks {n k:Nat} (s:State n k) (b:Nat):
    (F n k^((n+1)*b)) s=translate s ⟨b%(k+1),Nat.mod_lt _ (by omega)⟩:=by
  induction b with
  | zero=>funext i;simp [translate]
  | succ b ih=>
    rw [Nat.mul_succ,pow_add,Equiv.Perm.mul_apply]
    rw [←Equiv.Perm.mul_apply,←pow_add,Nat.add_comm,pow_add,Equiv.Perm.mul_apply,ih,pow_translate]
    have E:(⟨(b+1)%(k+1),Nat.mod_lt _ (by omega)⟩:Fin (k+1))=⟨b%(k+1),Nat.mod_lt _ (by omega)⟩+1:=by
      apply Fin.ext;simp [Fin.val_add,Nat.mod_add_mod,Fin.val_one]
    rw [E];funext i;simp [translate,add_assoc]

theorem translate_cycle {n k:Nat} (s:State n k) (d:Fin (k+1)):
    (F n k).SameCycle s (translate s d):=by
  have E:(F n k^((n+1)*d.val)) s=translate s d:=by rw [pow_blocks];congr;exact Nat.mod_eq_of_lt d.isLt
  rw [←E];exact SameCycle.rfl.pow_right

/-- A missing adjacent pair in the shifted representation is missing
    in the corresponding actual increment-register orbit phase. -/
theorem phase_miss {n k:Nat} {s:State n k} {r:Nat} (hr:r≤n+1)
    {a:Fin (k+1)} (h:GenericForcedPhase.MissPair s r a):
    GenericFree.Missing ((F n k^r) s) a ∧
      GenericFree.Missing ((F n k^r) s) (a+1):=by
  have H:∀ i, (F n k^r) s i≠a ∧ (F n k^r) s i≠a+1:=by
    intro i
    rw [pow_index s r hr]
    split
    · rename_i hi
      simpa [GenericForcedPhase.shifted,show ¬i.val+r<r by omega] using h ⟨i.val+r,hi⟩
    · rename_i hi
      have hh:i.val+r-(n+1)<r:=by have :=i.isLt;omega
      simpa [GenericForcedPhase.shifted,hh] using h ⟨i.val+r-(n+1),by have :=i.isLt;omega⟩
  exact ⟨fun i=>(H i).1,fun i=>(H i).2⟩

/-- Every nonfree increment-register orbit has a representative avoiding
    two adjacent letters, hence after relabeling only k-1 symbols are
    needed (the full alphabet has k+1 symbols). -/
theorem forced_representative {n k:Nat} (hk:2≤k) (s:State n k)
    (hf:¬GenericFree.Free s):
    ∃ t:State n k,(F n k).SameCycle s t ∧ ∀ i,(t i).val<k-1:=by
  obtain ⟨r,hr,a,H⟩:=(GenericForcedPhase.forced_iff hk s).mpr hf
  obtain ⟨ha,hb⟩:=phase_miss hr H
  let p:Fin (k+1):=⟨k-1,by omega⟩
  let q:=p-a
  let u:=(F n k^r) s
  let t:=translate u q
  refine ⟨t,SameCycle.trans SameCycle.rfl.pow_right (translate_cycle u q),?_⟩
  intro i
  have H1:t i≠p:=by
    intro E
    exact ha i (add_right_cancel (show u i+q=a+q by rw [show u i+q=t i from rfl,E];dsimp [q];abel))
  have Hp:p+1=(⟨k,by omega⟩:Fin (k+1)):=by
    apply Fin.ext
    simp [p,Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (show 1<k+1 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have H2:t i≠⟨k,by omega⟩:=by
    intro E
    apply hb i
    apply add_right_cancel (b:=q)
    change u i+q=(a+1)+q
    rw [show u i+q=t i from rfl,E,←Hp]
    dsimp [q];abel
  have Hn:(t i).val≠k-1:=fun V=>H1 (Fin.ext V)
  have Hm:(t i).val≠k:=fun V=>H2 (Fin.ext V)
  have :=(t i).isLt
  omega

theorem phase_miss_reverse {n k:Nat} {s:State n k} {r:Nat} (hr:r≤n+1)
    {a:Fin (k+1)}
    (ha:GenericFree.Missing ((F n k^r) s) a)
    (hb:GenericFree.Missing ((F n k^r) s) (a+1)):
    GenericForcedPhase.MissPair s r a:=by
  intro j
  by_cases hj:j.val<r
  · let p:Fin (n+1):=⟨j.val+n+1-r,by omega⟩
    have H:(F n k^r) s p=s j+1:=by
      rw [pow_index s r hr,dif_neg (by change ¬j.val+n+1-r+r<n+1;omega)]
      have E:(⟨p.val+r-(n+1),by have :=j.isLt;change j.val+n+1-r+r-(n+1)<n+1;omega⟩:Fin (n+1))=j:=Fin.ext (by change j.val+n+1-r+r-(n+1)=j.val;omega)
      rw [E]
    rw [GenericForcedPhase.shifted,if_pos hj,←H]
    exact ⟨ha p,hb p⟩
  · let p:Fin (n+1):=⟨j.val-r,by have :=j.isLt;omega⟩
    have H:(F n k^r) s p=s j:=by
      rw [pow_index s r hr,dif_pos (by have :=j.isLt;change j.val-r+r<n+1;omega)]
      congr 1
      apply Fin.ext
      change j.val-r+r=j.val
      omega
    rw [GenericForcedPhase.shifted,if_neg hj,←H]
    exact ⟨ha p,hb p⟩

theorem phase_form {n k:Nat} (s:State n k) (e:Nat):
    ∃ r<n+1,∃ q:Fin (k+1),
      (F n k^e) s=translate ((F n k^r) s) q:=by
  let r:=e%(n+1)
  let b:=e/(n+1)
  refine ⟨r,Nat.mod_lt _ (by omega),⟨b%(k+1),Nat.mod_lt _ (by omega)⟩,?_⟩
  have E:(n+1)*b+r=e:=by dsimp [r,b];exact Nat.div_add_mod e (n+1)
  rw [←E,pow_add,Equiv.Perm.mul_apply,pow_blocks]

theorem free_no_pair {n k:Nat} (hk:2≤k) {s t:State n k} (hs:GenericFree.Free s)
    (hc:(F n k).SameCycle s t) (a:Fin (k+1)):
    ¬(GenericFree.Missing t a ∧ GenericFree.Missing t (a+1)):=by
  intro ⟨ha,hb⟩
  obtain ⟨e,he⟩:=hc.exists_nat_pow_eq
  obtain ⟨r,hr,q,H⟩:=phase_form s e
  have E:t=translate ((F n k^r) s) q:=he.symm.trans H
  have A:GenericFree.Missing ((F n k^r) s) (a-q):=by
    intro i hi
    exact ha i (by rw [E];change (F n k^r) s i+q=a;rw [hi,sub_add_cancel])
  have B:GenericFree.Missing ((F n k^r) s) (a-q+1):=by
    intro i hi
    exact hb i (by rw [E];change (F n k^r) s i+q=a+1;rw [hi];abel)
  exact ((GenericForcedPhase.forced_iff hk s).mp ⟨r,hr.le,a-q,phase_miss_reverse hr.le A B⟩) hs

theorem free_cycle {n k:Nat} (hk:2≤k) {s t:State n k} (hs:GenericFree.Free s)
    (hc:(F n k).SameCycle s t):GenericFree.Free t:=by
  by_contra hf
  obtain ⟨r,hr,a,H⟩:=(GenericForcedPhase.forced_iff hk t).mpr hf
  exact free_no_pair hk hs (hc.pow_right (n:=r)) a (phase_miss hr H)
end GenericRegister
#print axioms GenericRegister.forced_representative
#print axioms GenericRegister.free_cycle
