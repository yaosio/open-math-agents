import FiveFastDecode
import Mathlib.Tactic
namespace FiveRawKey
open FiveRegister FiveDelta FiveCanonical FiveFastKey FiveFastDecode

def digit (n b x i:Nat):Nat:=x/b^(n-i)%b%5
def deltaDigit (n b x i:Nat):Nat:=
  if i=0 then ((5-digit n b x 0+digit n b x n)%5+4)%5
  else (5-digit n b x i+digit n b x (i-1))%5
def deltaCode (n b x:Nat):Nat :=
  Nat.ofDigits 5 ((List.range (n+1)).map (deltaDigit n b x)).reverse
def rawKey (n b x:Nat):Nat:=minRot n (deltaCode n b x) n

theorem deltaDigit_eq (n b x:Nat) (i:Fin (n+1)):
    deltaDigit n b x i.val=(delta (fastDecode n b x) i).val:=by
  unfold deltaDigit delta
  by_cases H:i.val=0
  · rw [if_pos H,dif_pos H]
    have E:i=0:=Fin.ext H
    simp [Fin.val_sub,fastDecode,digit,E,Fin.val_last, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  · rw [if_neg H,dif_neg H]
    simp [Fin.val_sub,fastDecode,digit]

theorem deltaCode_eq (n b x:Nat):deltaCode n b x=code (delta (fastDecode n b x)):=by
  unfold deltaCode code
  congr 2
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact deltaDigit_eq n b x ⟨i,by simpa using h1⟩

theorem rawKey_eq (n b x:Nat):rawKey n b x=fastKey (fastDecode n b x):=by
  unfold rawKey fastKey;rw [deltaCode_eq]

theorem rawKey_decode {n b x:Nat} (hb:2≤b) (hx:x<b^(n+1)):
    rawKey n b x=fastKey (FiveWordCode.decode n b x):=by
  rw [rawKey_eq,fastDecode_eq hb hx]
end FiveRawKey
#print axioms FiveRawKey.rawKey_decode
