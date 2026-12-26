import FiveWordCode
import Mathlib.Data.List.OfFn
import Mathlib.Tactic
namespace FiveFastKey
open Equiv Equiv.Perm FiveRegister FiveDelta FiveCanonical FiveOrbitKey FiveWordCode

def rotCode (n x:Nat):Nat := (x%5^n)*5 + x/5^n

theorem code_R {n:Nat} (s:State n):code (R n s)=rotCode n (code s):=by
  let tail:List Nat:=List.ofFn (fun i:Fin n=>(s i.succ).val)
  have Hs:List.ofFn (fun i=>(s i).val)=(s 0).val::tail:=by
    rw [List.ofFn_succ]
  have Hr:List.ofFn (fun i=>((R n s) i).val)=tail++[(s 0).val]:=by
    rw [List.ofFn_succ']
    simp [R_apply,append,head,tail,List.concat_eq_append]
  have ht:Nat.ofDigits 5 tail.reverse<5^n:=by
    have h:=Nat.ofDigits_lt_base_pow_length (by decide:1<5) (l:=tail.reverse) (by
      intro a ha
      obtain ⟨i,hi⟩:=List.mem_ofFn.mp (List.mem_reverse.mp ha)
      rw [←hi];exact (s i.succ).isLt)
    simpa [tail] using h
  have Hsc:code s=Nat.ofDigits 5 tail.reverse+5^n*(s 0).val:=by
    unfold code;rw [Hs,Nat.ofDigits_reverse_cons];simp [tail]
  have Hrc:code (R n s)=(s 0).val+5*Nat.ofDigits 5 tail.reverse:=by
    unfold code;rw [Hr,List.reverse_append];simp [Nat.ofDigits_cons]
  rw [Hrc,Hsc,rotCode,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by positivity),Nat.mod_eq_of_lt ht,Nat.div_eq_of_lt ht]
  ring

def minRot (n:Nat) (x:Nat):Nat→Nat
  | 0=>x
  | r+1=>min x (minRot n (rotCode n x) r)

theorem minRot_lower {n:Nat} (s:State n) (r i:Nat) (hi:i≤r):
    minRot n (code s) r≤code ((R n^i) s):=by
  induction r generalizing s i with
  | zero =>
    have :i=0:=by omega
    subst i;simp [minRot]
  | succ r ih =>
    unfold minRot
    cases i with
    | zero=>simp
    | succ i =>
      rw [←code_R,pow_succ,mul_apply]
      exact (min_le_right _ _).trans (ih (R n s) i (by omega))

theorem minRot_attained {n:Nat} (s:State n) (r:Nat):
    ∃ i≤r,minRot n (code s) r=code ((R n^i) s):=by
  induction r generalizing s with
  | zero=>exact ⟨0,by omega,by simp [minRot]⟩
  | succ r ih =>
    unfold minRot
    rw [←code_R]
    by_cases H:code s≤minRot n (code (R n s)) r
    · exact ⟨0,by omega,by rw [min_eq_left H];simp⟩
    · obtain ⟨i,hi,E⟩:=ih (R n s)
      refine ⟨i+1,by omega,?_⟩
      rw [min_eq_right (by omega),E,pow_succ,mul_apply]

def fastKey {n:Nat} (s:State n):Nat:=minRot n (code (delta s)) n

theorem fastKey_eq {n:Nat} (s:State n):fastKey s=key s:=by
  have A:=Finset.min'_mem (codes s) (codes_nonempty s)
  change key s∈codes s at A
  obtain ⟨i,hi,E⟩:=Finset.mem_image.mp A
  have h1:fastKey s≤key s:=by
    rw [←E]
    exact minRot_lower (delta s) n i (by simpa using hi)
  obtain ⟨j,hj,H⟩:=minRot_attained (delta s) n
  have h2:key s≤fastKey s:=by
    unfold fastKey;rw [H]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)
  omega

theorem fastKey_iff {n:Nat} (hn:0<n) {s t:State n}:
    fastKey s=fastKey t↔(F n).SameCycle s t:=by
  rw [fastKey_eq,fastKey_eq,key_iff hn]
end FiveFastKey
#print axioms FiveFastKey.fastKey_iff
