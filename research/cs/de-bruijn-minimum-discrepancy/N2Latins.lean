import CyclicLatin
import LatinProlong

namespace N2Latins

open CyclicLatin LatinProlong

def base {m : Nat} (hm : m%2=1) : Fin m → Fin m → Fin m := idempotentSquare hm

theorem base_latin {m : Nat} (hm : m%2=1) : Latin (base hm) :=
  ⟨idempotent_row hm, idempotent_col hm⟩

def first {m : Nat} (hm : m%2=1) : Option (Fin m) → Option (Fin m) → Option (Fin m) :=
  prolong (base hm) id id

theorem first_latin {m : Nat} (hm : m%2=1) : Latin (first hm) := by
  apply prolong_latin (base hm) id id (base_latin hm) (fun _=>rfl) (fun _=>rfl)
  have he : (fun a => base hm a (id a)) = id := by
    funext a
    exact idempotent_diag hm a
  rw [he]
  exact ⟨fun _ _ h=>h,fun a=>⟨a,rfl⟩⟩

def one (m : Nat) (hm : 1 < m) : Fin m := ⟨1,hm⟩

def zero (m : Nat) (hm : 1 < m) : Fin m := ⟨0,by omega⟩

theorem add_zero {m : Nat} (hm : 1 < m) (a : Fin m) : a+zero m hm = a := by
  apply Fin.ext
  simp [Fin.val_add,zero,Nat.mod_eq_of_lt a.isLt]

theorem shift_ne {m : Nat} (hm : 1 < m) (a : Fin m) : a+one m hm ≠ a := by
  intro h
  have h' : a+one m hm = a+zero m hm := by rw [h,add_zero]
  have h'' := (latin_add_row a).1 h'
  have hval := congrArg Fin.val h''
  simp [one,zero] at hval

def shift {m : Nat} (hm : 1<m) : Option (Fin m) → Option (Fin m) :=
  lift (fun a => a+one m hm)

def unshift {m : Nat} (hm : 1<m) : Option (Fin m) → Option (Fin m) :=
  lift (fun a => a-one m hm)

theorem shift_left {m : Nat} (hm : 1<m) (a : Option (Fin m)) :
    unshift hm (shift hm a) = a := by
  cases a <;> simp [unshift,shift,lift,add_sub_right]

theorem shift_right {m : Nat} (hm : 1<m) (a : Option (Fin m)) :
    shift hm (unshift hm a) = a := by
  cases a <;> simp [unshift,shift,lift,sub_add_right]

theorem first_transversal {m : Nat} (ho : m%2=1) (hm : 1<m) :
    LatinProlong.Bij (fun a => first ho a (shift hm a)) := by
  have E : (fun a => first ho a (shift hm a)) =
    lift (fun a => a+half ho (one m hm)) := by
    funext a
    cases a with
    | none => rfl
    | some a =>
      simp [first,shift,lift,prolong,shift_ne hm a,base,shifted_transversal_values]
  rw [E]
  exact lift_bij _ (latin_add_col _)

def second {m : Nat} (ho : m%2=1) (hm : 1<m) :
    Option (Option (Fin m)) → Option (Option (Fin m)) → Option (Option (Fin m)) :=
  prolong (first ho) (shift hm) (unshift hm)

theorem second_latin {m : Nat} (ho : m%2=1) (hm : 1<m) : Latin (second ho hm) :=
  prolong_latin (first ho) (shift hm) (unshift hm) (first_latin ho)
    (shift_left hm) (shift_right hm) (first_transversal ho hm)

end N2Latins

#print axioms N2Latins.first_latin
#print axioms N2Latins.first_transversal
#print axioms N2Latins.second_latin
