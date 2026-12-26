import Lean
namespace CyclicLatin

def Bij {A B : Type} (f : A → B) : Prop := Function.Injective f ∧ Function.Surjective f

theorem add_sub_right {m : Nat} (a b : Fin m) : a+b-b = a := by
  apply Fin.ext
  simp only [Fin.val_sub, Fin.val_add]
  rw [Nat.add_mod_mod]
  have hb := b.isLt
  rw [show m-b.val+(a.val+b.val)=m+a.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt a.isLt]

theorem sub_add_right {m : Nat} (a b : Fin m) : a-b+b = a := by
  apply Fin.ext
  simp only [Fin.val_sub, Fin.val_add]
  rw [Nat.mod_add_mod]
  have hb := b.isLt
  rw [show m-b.val+a.val+b.val=m+a.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt a.isLt]

theorem add_comm {m : Nat} (a b : Fin m) : a+b = b+a := by
  apply Fin.ext
  simp [Fin.val_add, Nat.add_comm]

theorem latin_add_row {m : Nat} (a : Fin m) : Bij (fun b : Fin m => a+b) := by
  refine ⟨?_,?_⟩
  · intro b c h
    change a+b=a+c at h
    rw [add_comm a b,add_comm a c] at h
    have he := congrArg (fun x : Fin m => x-a) h
    simpa [add_sub_right] using he
  · intro b
    exact ⟨b-a,by change a+(b-a)=b; rw [add_comm,sub_add_right]⟩

theorem latin_add_col {m : Nat} (b : Fin m) : Bij (fun a : Fin m => a+b) := by
  have H : (fun a : Fin m => a+b) = (fun a : Fin m => b+a) := by
    funext a; exact add_comm a b
  rw [H]
  exact latin_add_row b

theorem mod_double (m a : Nat) (ha : a < m) :
    (a+a)%m = if a+a < m then a+a else a+a-m := by
  split
  · rename_i h
    exact Nat.mod_eq_of_lt h
  · rename_i h
    have H : a+a = m+(a+a-m) := by omega
    calc
      (a+a)%m = (m+(a+a-m))%m := congrArg (fun x => x%m) H
      _ = (a+a-m)%m := Nat.add_mod_left m _
      _ = a+a-m := Nat.mod_eq_of_lt (by omega)

theorem double_inj {m : Nat} (hm : m%2=1) : Function.Injective (fun a : Fin m => a+a) := by
  intro a b h
  have he := congrArg Fin.val h
  simp only [Fin.val_add] at he
  rw [mod_double m a.val a.isLt, mod_double m b.val b.isLt] at he
  apply Fin.ext
  split at he <;> split at he <;> omega

theorem double_surj {m : Nat} (hm : m%2=1) : Function.Surjective (fun a : Fin m => a+a) := by
  intro b
  have bm := b.isLt
  by_cases he : b.val%2=0
  · let a : Fin m := ⟨b.val/2,by omega⟩
    refine ⟨a,Fin.ext ?_⟩
    change (a.val+a.val)%m = b.val
    rw [show a.val+a.val=b.val by simp [a]; omega, Nat.mod_eq_of_lt bm]
  · let a : Fin m := ⟨(b.val+m)/2,by omega⟩
    refine ⟨a,Fin.ext ?_⟩
    change (a.val+a.val)%m = b.val
    rw [show a.val+a.val=m+b.val by simp [a]; omega, Nat.add_mod_left,Nat.mod_eq_of_lt bm]


theorem add_assoc {m : Nat} (a b c : Fin m) : a+b+c = a+(b+c) := by
  apply Fin.ext
  simp only [Fin.val_add]
  rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

def half {m : Nat} (hm : m%2=1) (b : Fin m) : Fin m :=
  if b.val%2=0 then ⟨b.val/2,by have h:=b.isLt; omega⟩
  else ⟨(b.val+m)/2,by have h:=b.isLt; omega⟩

theorem double_half {m : Nat} (hm : m%2=1) (b : Fin m) :
    half hm b + half hm b = b := by
  apply Fin.ext
  unfold half
  split
  · rename_i he
    simp only [Fin.val_add]
    have H : b.val/2+b.val/2 = b.val := by omega
    rw [H,Nat.mod_eq_of_lt b.isLt]
  · rename_i he
    simp only [Fin.val_add]
    have H : (b.val+m)/2+(b.val+m)/2 = m+b.val := by omega
    rw [H,Nat.add_mod_left,Nat.mod_eq_of_lt b.isLt]

theorem half_double {m : Nat} (hm : m%2=1) (a : Fin m) :
    half hm (a+a) = a := by
  apply double_inj hm
  exact double_half hm (a+a)

theorem half_bij {m : Nat} (hm : m%2=1) : Bij (half hm) := by
  refine ⟨?_,?_⟩
  · intro a b h
    have H := congrArg (fun x : Fin m => x+x) h
    simpa [double_half] using H
  · intro a
    exact ⟨a+a,half_double hm a⟩

def idempotentSquare {m : Nat} (hm : m%2=1) (a b : Fin m) : Fin m :=
  half hm (a+b)

theorem idempotent_diag {m : Nat} (hm : m%2=1) (a : Fin m) :
    idempotentSquare hm a a = a := half_double hm a

theorem idempotent_row {m : Nat} (hm : m%2=1) (a : Fin m) :
    Bij (idempotentSquare hm a) := by
  refine ⟨?_,?_⟩
  · intro b c h
    apply (latin_add_row a).1
    exact (half_bij hm).1 h
  · intro b
    obtain ⟨c,hc⟩ := (half_bij hm).2 b
    obtain ⟨d,hd⟩ := (latin_add_row a).2 c
    exact ⟨d,by simp [idempotentSquare,hd,hc]⟩

theorem idempotent_col {m : Nat} (hm : m%2=1) (b : Fin m) :
    Bij (fun a => idempotentSquare hm a b) := by
  have E : (fun a => idempotentSquare hm a b) = idempotentSquare hm b := by
    funext a
    simp [idempotentSquare,add_comm a b]
  rw [E]
  exact idempotent_row hm b

theorem double_add {m : Nat} (a b : Fin m) : (a+b)+(a+b)=(a+a)+(b+b) := by
  rw [add_assoc, ← add_assoc b a b, add_comm b a, add_assoc, ← add_assoc]

theorem shifted_transversal_values {m : Nat} (hm : m%2=1) (a x : Fin m) :
    idempotentSquare hm a (a+x) = a+half hm x := by
  apply double_inj hm
  change half hm (a+(a+x))+half hm (a+(a+x)) =
    (a+half hm x)+(a+half hm x)
  rw [double_half,double_add,double_half,add_assoc]

end CyclicLatin

#print axioms CyclicLatin.latin_add_row
#print axioms CyclicLatin.double_inj
#print axioms CyclicLatin.double_surj
#print axioms CyclicLatin.idempotent_col
#print axioms CyclicLatin.shifted_transversal_values
