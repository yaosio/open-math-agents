import QuaternaryRegister

namespace QuaternaryDelta
open Equiv Equiv.Perm QuaternaryRegister

def delta {n:Nat} (s:State n) : State n :=
  fun i=>if h:i.val=0 then s (Fin.last n)-s 0-1 else
    s ⟨i.val-1,by have hi:=i.isLt;omega⟩-s i

def R (n:Nat) : Perm (State n) where
  toFun s:=append s (head s)
  invFun s:=Fin.cons (s (Fin.last n)) (fun i:Fin n=>s i.castSucc)
  left_inv s:=by
    funext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [append,head]
  right_inv s:=by
    funext i; refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [append,head]

@[simp] theorem R_apply {n:Nat} (s:State n) : R n s=append s (head s):=rfl

theorem delta_F {n:Nat} (hn:0<n) (s:State n) :
    delta (F n s)=R n (delta s) := by
  funext i
  rw [F_apply,R_apply]
  change (if h:i.val=0 then (append s (head s+1)) (Fin.last n)-(append s (head s+1)) 0-1
    else (append s (head s+1)) ⟨i.val-1,by have hi:=i.isLt;omega⟩-(append s (head s+1)) i) =
      append (delta s) (head (delta s)) i
  rw [append_index (delta s)]
  by_cases h0:i.val=0
  · have E:i=0:=Fin.ext h0
    subst i
    rw [dif_pos (show (0:Fin (n+1)).val=0 from rfl),dif_pos (show (0:Fin (n+1)).val<n from hn),append_index s _ (Fin.last n),dif_neg (by simp),
      append_index s _ 0,dif_pos (show (0:Fin (n+1)).val<n from hn)]
    change s 0+1-s ⟨0+1,by omega⟩-1 = delta s ⟨0+1,by omega⟩
    unfold delta
    rw [dif_neg (by change (0+1:Nat)≠0; omega)]
    simp
    abel
  · rw [dif_neg h0]
    by_cases hN:i.val<n
    · rw [dif_pos hN,append_index s,append_index s]
      have Hi:i.val-1<n:=by omega
      change (if h:i.val-1<n then s ⟨i.val-1+1,by omega⟩ else head s+1) -
        (if h:i.val<n then s ⟨i.val+1,by omega⟩ else head s+1)=delta s ⟨i.val+1,by omega⟩
      rw [dif_pos Hi,dif_pos hN]
      unfold delta
      rw [dif_neg (by change i.val+1≠0;omega)]
      have E:(⟨i.val-1+1,by have hi:=i.isLt;omega⟩:Fin (n+1))=i:=Fin.ext (by simp;omega)
      have E':(⟨i.val+1-1,by have hi:=i.isLt;omega⟩:Fin (n+1))=i:=Fin.ext (by simp)
      rw [E,E']
    · rw [dif_neg hN,append_index s,append_index s]
      have E:i.val=n:=by have hi:=i.isLt;omega
      have H:i.val-1<n:=by omega
      change (if h:i.val-1<n then s ⟨i.val-1+1,by omega⟩ else head s+1) -
        (if h:i.val<n then s ⟨i.val+1,by omega⟩ else head s+1)=delta s 0
      rw [dif_pos H,dif_neg hN]
      have hI: (⟨i.val-1+1,by have hi:=i.isLt;omega⟩:Fin (n+1))=Fin.last n := by
        apply Fin.ext; simp; omega
      rw [hI]
      simp [delta,head]
      abel

theorem delta_rotate {n:Nat} (hn:0<n) (s:State n) (t:Nat) :
    delta ((F n^t) s)=(R n^t) (delta s) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ',pow_succ',mul_apply,mul_apply,delta_F hn,ih]

theorem delta_translate {n:Nat} (s:State n) (d:Fin 4) : delta (translateQ s d)=delta s := by
  funext i
  unfold delta translateQ
  split <;> abel

theorem delta_eq {n:Nat} {s t:State n} (h:delta s=delta t) :
    t=translateQ s (t 0-s 0) := by
  let d:=t 0-s 0
  have H : ∀ (k:Nat) (hk:k<n+1), t ⟨k,hk⟩=s ⟨k,hk⟩+d := by
    intro k
    induction k with
    | zero => intro hk; change t 0=s 0+(t 0-s 0); abel
    | succ k ih =>
      intro hk
      have E := congrFun h (⟨k+1,hk⟩:Fin (n+1))
      have hz : (k+1:Nat)≠0:=by omega
      change (if H:(k+1:Nat)=0 then s (Fin.last n)-s 0-1 else
        s ⟨k+1-1,by omega⟩-s ⟨k+1,hk⟩) =
        (if H:(k+1:Nat)=0 then t (Fin.last n)-t 0-1 else
        t ⟨k+1-1,by omega⟩-t ⟨k+1,hk⟩) at E
      rw [dif_neg hz,dif_neg hz] at E
      have E':s ⟨k,by omega⟩-s ⟨k+1,hk⟩=t ⟨k,by omega⟩-t ⟨k+1,hk⟩:=by simpa using E
      rw [ih (by omega)] at E'
      calc
        t ⟨k+1,hk⟩ = (s ⟨k,by omega⟩ - s ⟨k+1,hk⟩) - s ⟨k,by omega⟩ +
            s ⟨k+1,hk⟩ + t ⟨k+1,hk⟩ := by abel
        _ = (s ⟨k,by omega⟩+d-t ⟨k+1,hk⟩) - s ⟨k,by omega⟩ +
            s ⟨k+1,hk⟩ + t ⟨k+1,hk⟩ := by rw [E']
        _ = s ⟨k+1,hk⟩ + d := by abel
  funext i
  exact H i.val i.isLt

theorem same_of_delta {n:Nat} (hn:0<n) {s t:State n} {k:Nat}
    (h:delta t=(R n^k) (delta s)) : (F n).SameCycle s t := by
  rw [←delta_rotate hn] at h
  obtain H:=delta_eq h.symm
  rw [H]
  exact SameCycle.rfl.pow_right.trans (translate_cycle _ _)

theorem change_index {n:Nat} (s:State n) (e:Fin 4) (i:Fin (n+1)) :
    changeHead s e i=if i.val=0 then s i+e else s i := by
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [changeHead]

def editAt {n:Nat} (s:State n) (r:Fin (n+1)) (e:Fin 4) : State n :=
  fun i=>if i=r then s i-e else if i=r+1 then s i+e else s i

theorem delta_change {n:Nat} (hn:0<n) (s:State n) (e:Fin 4) :
    delta (changeHead s e)=editAt (delta s) 0 e := by
  funext i
  unfold delta editAt
  by_cases h0:i.val=0
  · have E:i=0:=Fin.ext h0
    subst i
    simp only [Fin.val_zero,dif_pos rfl,if_pos rfl,change_index]
    simp [Nat.ne_of_gt hn]
    abel
  · have hne:i≠0:=fun H=>h0 (congrArg Fin.val H)
    rw [dif_neg h0,if_neg hne]
    simp only [dif_neg h0]
    rw [change_index,change_index]
    by_cases h1:i.val=1
    · have E:i=1:=by
        apply Fin.ext
        change i.val=1%(n+1)
        rw [Nat.mod_eq_of_lt (by omega:1<n+1)]
        exact h1
      have Hp : (⟨i.val-1,by have hi:=i.isLt;omega⟩:Fin (n+1)).val=0 := by simp [h1]
      rw [if_pos Hp,if_neg h0,if_pos (by simpa using E)]
      abel
    · have Hp : (⟨i.val-1,by have hi:=i.isLt;omega⟩:Fin (n+1)).val≠0 := by simp;omega
      have Hi:i≠(0:Fin (n+1))+1 := by
        intro H; apply h1; rw [H]; simp [Fin.val_one,show 1<n+1 by omega]
      rw [if_neg Hp,if_neg h0,if_neg Hi]

theorem R_index {n:Nat} (s:State n) (k:Nat) (i:Fin (n+1)) :
    (R n^k) s i=s ⟨(i.val+k)%(n+1),Nat.mod_lt _ (by omega)⟩ := by
  induction k generalizing i with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ',mul_apply,R_apply,append_index]
    split
    · rename_i h
      rw [ih]
      apply congrArg s
      apply Fin.ext
      simp
      congr 1; omega
    · rename_i h
      have E:i.val=n:=by have hi:=i.isLt;omega
      unfold head
      rw [ih]
      apply congrArg s
      apply Fin.ext
      simp [E,show n+(k+1)=n+1+k by omega,Nat.add_mod_left]

theorem R_fin_index {n:Nat} (s:State n) (k:Nat) (i:Fin (n+1)) :
    (R n^k) s i=s (i+⟨k%(n+1),Nat.mod_lt _ (by omega)⟩) := by
  rw [R_index]
  apply congrArg s
  apply Fin.ext
  simp [Fin.val_add,Nat.add_mod_mod]

theorem edit_rotate {n:Nat} (s:State n) (r:Fin (n+1)) (e:Fin 4) :
    (R n^r.val) (editAt s r e)=editAt ((R n^r.val) s) 0 e := by
  funext i
  rw [R_fin_index]
  have E : (⟨r.val%(n+1),Nat.mod_lt _ (by omega)⟩:Fin (n+1))=r :=
    Fin.ext (Nat.mod_eq_of_lt r.isLt)
  rw [E]
  unfold editAt
  have H1:i+r=r ↔ i=0 := by simp
  have H2:i+r=r+1 ↔ i=0+1 := by rw [add_comm r 1,zero_add,add_right_cancel_iff]
  simp only [H1,H2,R_fin_index,E]

theorem edit_same {n:Nat} (s:State n) (r:Fin (n+1)) (a b:Fin 4) :
    editAt (editAt s r a) r b = editAt s r (a+b) := by
  funext i
  unfold editAt
  split_ifs <;> abel

theorem edit_comm {n:Nat} (s:State n) (r t:Fin (n+1)) (a b:Fin 4) :
    editAt (editAt s r a) t b = editAt (editAt s t b) r a := by
  funext i
  unfold editAt
  split_ifs <;> abel

theorem rotate_edit_any {n:Nat} (s:State n) (r:Fin (n+1)) (k:Nat) (e:Fin 4) :
    (R n^k) (editAt s r e) =
      editAt ((R n^k) s) (r-⟨k%(n+1),Nat.mod_lt _ (by omega)⟩) e := by
  funext i
  rw [R_fin_index]
  unfold editAt
  let j:Fin (n+1):=⟨k%(n+1),Nat.mod_lt _ (by omega)⟩
  change (if i+j=r then s (i+j)-e else if i+j=r+1 then s (i+j)+e else s (i+j)) =
      (if i=r-j then (R n^k) s i-e else if i=r-j+1 then (R n^k) s i+e else (R n^k) s i)
  rw [R_fin_index]
  have H:i+j=r ↔ i=r-j := eq_sub_iff_add_eq.symm
  have H':i+j=r+1 ↔ i=r-j+1 := by
    rw [←eq_sub_iff_add_eq]
    have E:r+1-j=r-j+1:=by abel
    rw [E]
  simp only [H,H']
  rfl

end QuaternaryDelta
#print axioms QuaternaryDelta.rotate_edit_any
#print axioms QuaternaryDelta.edit_rotate
#print axioms QuaternaryDelta.delta_change
#print axioms QuaternaryDelta.same_of_delta
