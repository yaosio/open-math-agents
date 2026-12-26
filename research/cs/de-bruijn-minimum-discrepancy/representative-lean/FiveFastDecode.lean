import FiveFastKey
import Mathlib.Tactic
namespace FiveFastDecode
open FiveRegister FiveCanonical FiveWordCode FiveFastKey

def fastDecode (n b x:Nat):State n:=fun i =>
  ⟨(x/b^(n-i.val)%b)%5,Nat.mod_lt _ (by decide)⟩

theorem digitsAppend_getD (b l x i:Nat):
    (Nat.digitsAppend b l x).getD i 0=(b.digits x).getD i 0:=by
  simp only [Nat.digitsAppend,List.getD_eq_getElem?_getD]
  by_cases H:i<(b.digits x).length
  · rw [List.getElem?_append_left H]
  · have h : (b.digits x).length ≤ i := by omega
    rw [List.getElem?_append_right h,List.getElem?_eq_none h]
    simp only [List.getElem?_replicate]; split <;> rfl

theorem fastDecode_eq {n b x:Nat} (hb:2≤b) (hx:x<b^(n+1)):
    fastDecode n b x=decode n b x:=by
  funext i
  apply Fin.ext
  have H:(Nat.digitsAppend b (n+1) x).length=n+1:=Nat.length_digitsAppend (by omega) _ hx
  have Hi:i.val<(Nat.digitsAppend b (n+1) x).reverse.length:=by simpa [H] using i.isLt
  have Hj:n-i.val<(Nat.digitsAppend b (n+1) x).length:=by rw [H];have :=i.isLt;omega
  simp only [fastDecode,decode,Fin.val_mk,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem Hi,Option.getD_some,List.getElem_reverse Hi]
  simp only [H,Nat.add_sub_cancel]
  have E := digitsAppend_getD b (n+1) x (n-i.val)
  rw [Nat.getD_digits x _ hb,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem Hj] at E
  simp only [Option.getD_some] at E
  rw [E]

def fastKeyCode (n x:Nat):Nat:=fastKey (fastDecode n 5 x)

theorem fastKeyCode_eq {n x:Nat} (hx:x<5^(n+1)):
    fastKeyCode n x=fastKey (decode n 5 x):=by
  unfold fastKeyCode;rw [fastDecode_eq (by decide) hx]

theorem fastDecode3_covers {n:Nat} (s:State n) (h:∀i,(s i).val<3):
    ∃ x<3^(n+1),fastDecode n 3 x=s:=by
  obtain ⟨x,hx,H⟩:=decode3_covers s h
  exact ⟨x,hx,(fastDecode_eq (by decide) hx).trans H⟩
end FiveFastDecode
#print axioms FiveFastDecode.fastKeyCode_eq
