import FiveNumericChecks
import Mathlib.Tactic
namespace FiveNumericRegister
open Equiv Equiv.Perm FiveRegister FiveCanonical FiveWordCode FiveFastDecode
set_option maxHeartbeats 0

theorem code_append {n:Nat} (s:State n) (b:Fin 5):
    code (append s b)=(code s%5^n)*5+b.val:=by
  let tail:List Nat:=List.ofFn (fun i:Fin n=>(s i.succ).val)
  have Hs:List.ofFn (fun i=>(s i).val)=(s 0).val::tail:=by rw [List.ofFn_succ]
  have Hr:List.ofFn (fun i=>((append s b) i).val)=tail++[b.val]:=by
    rw [List.ofFn_succ']
    simp [append,head,tail,List.concat_eq_append]
  have ht:Nat.ofDigits 5 tail.reverse<5^n:=by
    have h:=Nat.ofDigits_lt_base_pow_length (by decide:1<5) (l:=tail.reverse) (by
      intro a ha
      obtain ⟨i,hi⟩:=List.mem_ofFn.mp (List.mem_reverse.mp ha)
      rw [←hi];exact (s i.succ).isLt)
    simpa [tail] using h
  have Hsc:code s=Nat.ofDigits 5 tail.reverse+5^n*(s 0).val:=by
    unfold code;rw [Hs,Nat.ofDigits_reverse_cons];simp [tail]
  have Hrc:code (append s b)=b.val+5*Nat.ofDigits 5 tail.reverse:=by
    unfold code;rw [Hr,List.reverse_append];simp [Nat.ofDigits_cons]
  rw [Hrc,Hsc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
  ring

theorem code_fastDecode {n x:Nat} (hx:x<5^(n+1)):
    code (fastDecode n 5 x)=x:=by
  rw [fastDecode_eq (by decide) hx,code_eq_encode]
  exact encode_decode (by decide) le_rfl hx

theorem append_numeric {n x y:Nat} (hx:x<5^(n+1)) (hy:y<5^(n+1))
    (h:y/5=x%5^n):
    fastDecode n 5 y=append (fastDecode n 5 x) ⟨y%5,Nat.mod_lt _ (by decide)⟩:=by
  apply code_inj
  rw [code_fastDecode hy,code_append,code_fastDecode hx,←h]
  simp only [Fin.val_mk]
  omega

def stepCode (n x:Nat):Nat:=(x%5^n)*5+(x/5^n%5+1)%5

theorem code_F {n x:Nat} (hx:x<5^(n+1)):
    code (F n (fastDecode n 5 x))=stepCode n x:=by
  rw [F_apply,code_append,code_fastDecode hx]
  unfold stepCode head fastDecode
  simp [Fin.val_add]

theorem F_numeric {n x y:Nat} (hx:x<5^(n+1)) (hy:y<5^(n+1)) (H:y=stepCode n x):
    F n (fastDecode n 5 x)=fastDecode n 5 y:=by
  apply code_inj
  rw [code_F hx,code_fastDecode hy,←H]

end FiveNumericRegister
#print axioms FiveNumericRegister.append_numeric
#print axioms FiveNumericRegister.F_numeric
