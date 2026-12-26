import FiveCanonical
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic
namespace FiveWordCode
open FiveRegister FiveCanonical

def digitsOf {n:Nat} (s:State n):List Nat := (List.ofFn (fun i=>(s i).val)).reverse
def encode {n:Nat} (b:Nat) (s:State n):Nat := Nat.ofDigits b (digitsOf s)
def decode (n b x:Nat):State n := fun i =>
  ⟨((Nat.digitsAppend b (n+1) x).reverse.getD i.val 0)%5,Nat.mod_lt _ (by decide)⟩

theorem digitsOf_valid {n b:Nat} (s:State n) (h:∀ i,(s i).val<b):
    (digitsOf s).length=n+1 ∧ ∀ x∈digitsOf s,x<b := by
  constructor
  · simp [digitsOf]
  · intro x hx
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hx)
    rw [←hi];exact h i

theorem encode_lt {n b:Nat} (hb:1<b) (s:State n) (h:∀ i,(s i).val<b):
    encode b s<b^(n+1) := Nat.mapsTo_ofDigits hb _ (digitsOf_valid s h)

theorem decode_encode {n b:Nat} (hb:1<b) (s:State n) (h:∀ i,(s i).val<b):
    decode n b (encode b s)=s := by
  have E:Nat.digitsAppend b (n+1) (encode b s)=digitsOf s :=
    (Nat.setInvOn_digitsAppend_ofDigits hb (n+1)).1 (digitsOf_valid s h)
  funext i
  apply Fin.ext
  simp only [decode,E,digitsOf,List.reverse_reverse,List.getD]
  rw [List.getElem?_eq_getElem (by simp; have :=i.isLt; omega),List.getElem_ofFn]
  simp [Nat.mod_eq_of_lt (s i).isLt]

theorem encode_decode {n b:Nat} (hb:1<b) (hb5:b≤5) {x:Nat} (hx:x<b^(n+1)):
    encode b (decode n b x)=x := by
  have H := (Nat.setInvOn_digitsAppend_ofDigits hb (n+1)).2 (show x∈{x:Nat|x<b^(n+1)} from hx)
  change Nat.ofDigits b (Nat.digitsAppend b (n+1) x)=x at H
  have E:digitsOf (decode n b x)=Nat.digitsAppend b (n+1) x:=by
    unfold digitsOf
    apply List.reverse_inj.mp
    rw [List.reverse_reverse]
    apply List.ext_getElem
    · simp [Nat.length_digitsAppend hb _ hx]
    · intro i h1 h2
      have hlen : ((Nat.digitsAppend b (n+1) x).reverse).length=n+1:=by simp [Nat.length_digitsAppend hb _ hx]
      have hi:i<(Nat.digitsAppend b (n+1) x).reverse.length:=by simpa [hlen] using h1
      simp only [List.getElem_ofFn,decode,List.getD,Fin.val_mk]
      rw [List.getElem?_eq_getElem hi]
      simp only [Option.getD_some]
      have hlt:=Nat.lt_of_mem_digitsAppend hb (n+1) _ (List.mem_reverse.mp (List.getElem_mem hi))
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hb5)
  exact (congrArg (Nat.ofDigits b) E).trans H

theorem code_eq_encode {n:Nat} (s:State n):code s=encode 5 s:=rfl

theorem decode3_covers {n:Nat} (s:State n) (h:∀ i,(s i).val<3):
    ∃ x<3^(n+1),decode n 3 x=s := ⟨encode 3 s,encode_lt (by decide) s h,decode_encode (by decide) s h⟩
end FiveWordCode
#print axioms FiveWordCode.decode3_covers
#print axioms FiveWordCode.encode_decode
