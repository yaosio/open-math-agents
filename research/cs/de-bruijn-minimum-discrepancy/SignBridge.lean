import DoubleReroot
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Option

namespace SignBridge
open PathDouble LatinProlong DoubleReroot Reroot Equiv Equiv.Perm BuildAlternating

noncomputable def asPerm {A:Type} (f:A→A) (h:Bij f) : Equiv.Perm A :=
  Equiv.ofBijective f h

noncomputable def endPerm {A:Type} (P:System A) : Equiv.Perm A :=
  asPerm P.finish P.finish_bij

@[simp] theorem asPerm_apply {A:Type} (f:A→A) (h:Bij f) (a:A) : asPerm f h a=f a := rfl
@[simp] theorem endPerm_apply {A:Type} (P:System A) (a:A) : endPerm P a=P.finish a := rfl

variable {A:Type} [DecidableEq A] [Fintype A]
variable (P Q:System A) (a:A) (O:BuildAlternating.CyclicOrder A)
  (L:A→A→A) (hL:Latin L) (t:A→A) (ht:Bij t) (hc:Bij (fun a=>L a (t a)))

noncomputable def rhoPerm : Equiv.Perm A :=
  (asPerm t ht).symm.trans ((asPerm (L (O.prev a)) (hL.1 _)).symm.trans
    ((asPerm (L a) (hL.1 _)).trans (asPerm t ht)))
-- Use right-to-left composition consistent with permutation multiplication.
noncomputable def rhoPerm' : Equiv.Perm A :=
  (asPerm t ht)⁻¹ * (asPerm (L (O.prev a)) (hL.1 _))⁻¹ *
    asPerm (L a) (hL.1 _) * asPerm t ht

theorem rhoPerm_apply (b:A) : rhoPerm' a O L hL t ht b=rho a O L hL t ht b := by
  apply ht.1
  apply (hL.1 (O.prev a)).1
  rw [rho_eq a O L hL t ht b]
  change (asPerm (L (O.prev a)) (hL.1 _)) ((asPerm t ht)
    ((asPerm t ht).symm ((asPerm (L (O.prev a)) (hL.1 _)).symm (L a (t b))))) = L a (t b)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem exchange_eq (b:Sum A A) :
    exchange a b=Equiv.swap (Sum.inl a : Sum A A) (Sum.inr a) b := by
  cases b with
  | inl x => by_cases h:x=a <;> simp [exchange,h,Equiv.swap_apply_def]
  | inr x => by_cases h:x=a <;> simp [exchange,h,Equiv.swap_apply_def]

theorem end_perm_formula :
    endPerm (reroot (double P Q (BuildAlternating.build O L hL t ht hc)) (.inl a)) *
      Equiv.swap (Sum.inl a : Sum A A) (Sum.inr a) =
    Equiv.sumCongr (endPerm (reroot P a)) (rhoPerm' a O L hL t ht) := by
  ext b
  rw [mul_apply,←exchange_eq,endPerm_apply,finish_formula]
  cases b <;> simp [rhoPerm_apply]

theorem end_sign_formula :
    sign (endPerm (reroot (double P Q (BuildAlternating.build O L hL t ht hc)) (.inl a))) =
      -(sign (endPerm (reroot P a)) * sign (rhoPerm' a O L hL t ht)) := by
  have H:=congrArg sign (end_perm_formula P Q a O L hL t ht hc)
  rw [sign_mul,sign_swap (by simp),sign_sumCongr] at H
  have J:=congrArg (fun x:ℤˣ => x * (-1)) H
  simpa [mul_assoc] using J

theorem rho_sign :
    sign (rhoPerm' a O L hL t ht) =
      sign (asPerm (L (O.prev a)) (hL.1 _)) * sign (asPerm (L a) (hL.1 _)) := by
  simp only [rhoPerm',sign_mul,sign_inv]
  have H := Int.units_mul_self (sign (asPerm t ht))
  calc
    _ = (sign (asPerm t ht) * sign (asPerm t ht)) *
      (sign (asPerm (L (O.prev a)) (hL.1 _)) * sign (asPerm (L a) (hL.1 _))) := by ac_rfl
    _ = _ := by simp [H]

end SignBridge
#print axioms SignBridge.end_sign_formula
#print axioms SignBridge.rho_sign
