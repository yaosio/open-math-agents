import SignBridge
import N2SecondTrans

namespace MixedSign
open SignBridge LatinProlong CyclicLatin N2Latins Equiv Equiv.Perm

theorem add_sign {m:Nat} (ho:m%2=1) (b:Fin m) :
    sign (asPerm (fun a=>a+b) (CyclicLatin.latin_add_col b))=1 := by
  let d:=half ho b
  let p:=asPerm (fun a=>a+d) (CyclicLatin.latin_add_col d)
  have E : asPerm (fun a=>a+b) (CyclicLatin.latin_add_col b)=p*p := by
    apply Equiv.ext
    intro a
    change a+b=(a+d)+d
    rw [CyclicLatin.add_assoc,show d+d=b from double_half ho b]
  rw [E,sign_mul,Int.units_mul_self]

theorem none_row_eq {m:Nat} (ho:m%2=1) (hm:1<m) :
    N2Latins.second ho hm none =
      lift (lift (fun b => (b-N2Latins.one m hm)+half ho (N2Latins.one m hm))) := by
  funext b
  cases b with
  | none => rfl
  | some b =>
    cases b with
    | none => rfl
    | some b =>
      have hsh : (b-N2Latins.one m hm)+N2Latins.one m hm=b := sub_add_right _ _
      have hne : b≠b-N2Latins.one m hm := by
        intro h
        have H:=N2Latins.shift_ne hm (b-N2Latins.one m hm)
        exact H (hsh.trans h)
      simp [N2Latins.second,prolong,unshift,lift,N2Latins.first,hne,N2Latins.base]
      have H:=shifted_transversal_values ho (b-N2Latins.one m hm) (N2Latins.one m hm)
      rw [hsh] at H
      exact H

theorem row_none_sign {m:Nat} (ho:m%2=1) (hm:1<m) :
    sign (asPerm (N2Latins.second ho hm none) ((N2Latins.second_latin ho hm).1 _))=1 := by
  let p:=asPerm (fun a=>a+N2Latins.one m hm) (CyclicLatin.latin_add_col _)
  let q:=asPerm (fun a=>a+half ho (N2Latins.one m hm)) (CyclicLatin.latin_add_col _)
  have E : asPerm (N2Latins.second ho hm none) ((N2Latins.second_latin ho hm).1 _)=
      (p.symm.trans q).optionCongr.optionCongr := by
    apply Equiv.ext
    intro b
    change N2Latins.second ho hm none b = _
    rw [none_row_eq]
    cases b with
    | none => rfl
    | some b =>
      cases b with
      | none => rfl
      | some b =>
        have H:p.symm b=b-N2Latins.one m hm := by
          apply p.injective
          rw [p.apply_symm_apply]
          change b=(b-N2Latins.one m hm)+N2Latins.one m hm
          exact (sub_add_right _ _).symm
        change some (some ((b-N2Latins.one m hm)+half ho (N2Latins.one m hm))) =
          some (some (q (p.symm b)))
        rw [H]
        rfl
  rw [E,Equiv.optionCongr_sign,Equiv.optionCongr_sign,sign_trans,sign_symm,add_sign ho,add_sign ho]
  rfl

theorem row_e_sign {m:Nat} (ho:m%2=1) (hm:1<m) :
    sign (asPerm (N2Latins.second ho hm (some none)) ((N2Latins.second_latin ho hm).1 _))=(-1) := by
  have E : asPerm (N2Latins.second ho hm (some none)) ((N2Latins.second_latin ho hm).1 _) =
    Equiv.swap (some none : Option (Option (Fin m))) none := by
    apply Equiv.ext
    intro b
    change N2Latins.second ho hm (some none) b = _
    cases b with
    | none => simp [N2Latins.second,prolong,shift,lift,N2Latins.first,Equiv.swap_apply_def]
    | some b =>
      cases b with
      | none => simp [N2Latins.second,prolong,shift,lift,N2Latins.first,Equiv.swap_apply_def]
      | some b =>
        simp [N2Latins.second,prolong,shift,lift,N2Latins.first,N2Latins.base,
          CyclicLatin.idempotent_diag,Equiv.swap_apply_def]
  rw [E,sign_swap (by simp)]

end MixedSign
#print axioms MixedSign.row_none_sign
#print axioms MixedSign.row_e_sign
