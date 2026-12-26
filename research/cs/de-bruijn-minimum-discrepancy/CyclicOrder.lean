import BuildAlternating
import CyclicLatin

namespace CyclicOrder
open CyclicLatin LatinProlong CycleSplice BuildAlternating

theorem nodup_ofFn {A : Type} {n : Nat} (f : Fin n → A) (hf : Function.Injective f) :
    (List.ofFn f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.nodup_cons]
    refine ⟨?_,ih (fun i=>f i.succ) (fun i j h=>Fin.ext (by have he:=hf h; exact Nat.succ.inj (congrArg Fin.val he)))⟩
    · intro h
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
      have H := congrArg Fin.val (hf hi)
      simp at H

-- Adjacent-list membership is characterised exactly by the index of the pair.
theorem chain_get {A : Type} (l : List A) (a b : A) :
    (a,b) ∈ chain l ↔ ∃ i, ∃ h : i+1<l.length,
      l[i]'(by omega) = a ∧ l[i+1]=b := by
  induction l with
  | nil => simp [chain]
  | cons x l ih =>
    cases l with
    | nil => simp [chain]
    | cons y l =>
      have E : chain (x::y::l) = (x,y)::chain (y::l) := rfl
      rw [E,List.mem_cons]
      constructor
      · intro h
        rcases h with h|h
        · exact ⟨0,by simp,by simpa using (congrArg Prod.fst h).symm,by simpa using (congrArg Prod.snd h).symm⟩
        · obtain ⟨i,hi,h1,h2⟩ := ih.mp h
          refine ⟨i+1,by simp at hi ⊢; omega,?_,?_⟩
          · simpa using h1
          · simpa [Nat.add_assoc] using h2
      · intro ⟨i,hi,h1,h2⟩
        cases i with
        | zero =>
          left; simp at h1 h2; exact Prod.ext h1.symm h2.symm
        | succ i =>
          right
          apply ih.mpr
          exact ⟨i,by simp at hi ⊢; omega,by simpa using h1,by simpa [Nat.succ_eq_add_one,Nat.add_assoc] using h2⟩

def one (m : Nat) (hm : 1<m) : Fin m := ⟨1,hm⟩
def zero (m : Nat) (hm : 1<m) : Fin m := ⟨0,by omega⟩
def last (m : Nat) (hm : 1<m) : Fin m := ⟨m-1,by omega⟩
def next {m : Nat} (hm : 1<m) (a : Fin m) := a+one m hm
def prev {m : Nat} (hm : 1<m) (a : Fin m) := a-one m hm
def row {m : Nat} (a : Fin m) : List (Fin m) := List.ofFn (fun r=>a+r)

theorem prev_next {m : Nat} (hm : 1<m) (a : Fin m) : prev hm (next hm a)=a :=
  add_sub_right a (one m hm)

theorem next_prev {m : Nat} (hm : 1<m) (a : Fin m) : next hm (prev hm a)=a :=
  sub_add_right a (one m hm)

theorem add_last {m : Nat} (hm : 1<m) (a : Fin m) : a+last m hm=prev hm a := by
  apply Fin.ext
  simp [Fin.val_add,Fin.val_sub,last,prev,one,Nat.add_comm]

theorem add_zero {m : Nat} (hm : 1<m) (a : Fin m) : a+zero m hm=a := by
  apply Fin.ext
  simp [Fin.val_add,zero,Nat.mod_eq_of_lt a.isLt]

theorem fin_succ_add {m : Nat} (hm : 1<m) (i : Nat) (hi:i+1<m) :
    (⟨i,by omega⟩ : Fin m)+one m hm=⟨i+1,hi⟩ := by
  apply Fin.ext
  simp [Fin.val_add,one,Nat.mod_eq_of_lt hi]

theorem row_head {m : Nat} (hm : 1<m) (a : Fin m) : (row a).head?=some a := by
  rw [List.head?_eq_getElem?,row,List.getElem?_ofFn,dif_pos (by omega : 0<m)]
  exact congrArg some (add_zero hm a)

theorem row_last {m : Nat} (hm : 1<m) (a : Fin m) : (row a).getLast?=some (prev hm a) := by
  rw [List.getLast?_eq_getElem?,row,List.length_ofFn,List.getElem?_ofFn,dif_pos (by omega : m-1<m)]
  exact congrArg some (add_last hm a)

theorem row_nodup {m : Nat} (a : Fin m) : (row a).Nodup :=
  nodup_ofFn _ (latin_add_row a).1

theorem row_full {m : Nat} (a b : Fin m) : b∈row a :=
  List.mem_ofFn.mpr ((latin_add_row a).2 b)

theorem row_get {m : Nat} (s : Fin m) (i : Nat) (hi : i<m) :
    (row s)[i]'(by simpa [row] using hi) = s+⟨i,hi⟩ := by
  unfold row
  rw [List.getElem_ofFn]

theorem row_arcs {m : Nat} (hm : 1<m) (s a b : Fin m) :
    (a,b)∈chain (row s) ↔ a≠prev hm s ∧ b=next hm a := by
  rw [chain_get]
  constructor
  · intro ⟨i,hi,h1,h2⟩
    have hi' : i+1<m := by simpa [row] using hi
    rw [row_get s i (by omega : i<m)] at h1
    rw [row_get s (i+1) hi'] at h2
    refine ⟨?_,?_⟩
    · intro he
      have h := (latin_add_row s).1 (h1.trans (he.trans (add_last hm s).symm))
      have H := congrArg Fin.val h
      simp [last] at H
      omega
    · rw [←h1,←h2,next,add_assoc,fin_succ_add hm i hi']
  · intro ⟨h1,h2⟩
    obtain ⟨r,hr⟩ := (latin_add_row s).2 a
    have hn : r.val+1<m := by
      by_cases H : r.val+1<m
      · exact H
      · exfalso
        have h : r.val=m-1 := by have H0:=r.isLt; omega
        have he : r=last m hm := Fin.ext h
        exact h1 (hr.symm.trans (he ▸ add_last hm s))
    refine ⟨r.val,by simpa [row] using hn,?_,?_⟩
    · rw [row_get s r.val r.isLt]
      exact hr
    · change s+r = a at hr
      rw [row_get s (r.val+1) hn,←fin_succ_add hm r.val hn,←add_assoc]
      change s+r+one m hm = b
      rw [hr]
      exact h2.symm

def build (m : Nat) (hm : 1<m) : BuildAlternating.CyclicOrder (Fin m) where
  next := next hm
  prev := prev hm
  left := prev_next hm
  right := next_prev hm
  row := row
  head := row_head hm
  last := row_last hm
  nodup := row_nodup
  full := row_full
  arcs := row_arcs hm

end CyclicOrder

#print axioms CyclicOrder.build
