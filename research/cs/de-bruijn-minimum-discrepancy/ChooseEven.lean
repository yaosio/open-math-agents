import MixedSign
import CycleEndpoint
import IndexedCycle

namespace ChooseEven
open Equiv Equiv.Perm PathDouble LatinProlong SignBridge DoubleReroot Reroot IsoCore

theorem perm_two {A:Type} [DecidableEq A] (a b x y:A) (hab:a≠b) (hxy:x≠y) :
    ∃ p:Equiv.Perm A, p a=x ∧ p b=y := by
  let f:=Equiv.swap a x
  have H:f a=x := Equiv.swap_apply_left _ _
  have h:f b≠x := fun he=>hab (f.injective (H.trans he.symm))
  let g:=Equiv.swap (f b) y
  refine ⟨g*f,?_,?_⟩
  · rw [mul_apply,H]
    exact Equiv.swap_apply_of_ne_of_ne h.symm hxy
  · exact Equiv.swap_apply_left _ _

theorem choose_product {A:Type} (rowSign:A→ℤˣ) (x y z:A)
    (hxy:x≠y) (hxz:x≠z) (hyz:y≠z) (hp:rowSign x=1) (hn:rowSign y=(-1))
    (d:ℤˣ) : ∃ r s, r≠s ∧ rowSign r * rowSign s=d := by
  rcases Int.units_eq_one_or d with hd|hd
  · rcases Int.units_eq_one_or (rowSign z) with hz|hz
    · exact ⟨x,z,hxz,by rw [hp,hz,hd]; simp⟩
    · exact ⟨y,z,hyz,by rw [hn,hz,hd]; simp⟩
  · exact ⟨x,y,hxy,by rw [hp,hn,hd]; simp⟩

variable {A:Type} [DecidableEq A] [Fintype A]

theorem rearrange_latin (L:A→A→A) (hL:Latin L) (p:Equiv.Perm A) :
    Latin (fun a b=>L (p a) b) := by
  exact ⟨fun a=>hL.1 _,fun b=>comp_bij p (fun a=>L a b) p.bijective (hL.2 b)⟩

theorem even_system (P:System A) (a:A) (O:BuildAlternating.CyclicOrder A)
    (ha:O.prev a≠a) (L:A→A→A) (hL:Latin L) (t:A→A) (ht:Bij t)
    (hc:Bij (fun a=>L a (t a))) (x y z:A)
    (hxy:x≠y) (hxz:x≠z) (hyz:y≠z)
    (hp:sign (asPerm (L x) (hL.1 x))=1) (hn:sign (asPerm (L y) (hL.1 y))=(-1)) :
    ∃ Q:System (Sum A A), sign (endPerm Q)=1 := by
  let d:=sign (endPerm (reroot P a))
  obtain ⟨r,s,hrs,hprod⟩:= choose_product (fun b=>sign (asPerm (L b) (hL.1 b)))
    x y z hxy hxz hyz hp hn (-d)
  obtain ⟨p,hr,hs⟩:=perm_two (O.prev a) a r s ha hrs
  let K : A→A→A := fun a b=>L (p a) b
  let kL:=rearrange_latin L hL p
  let v : A→A := fun a=>t (p a)
  let hv : Bij v := comp_bij p t p.bijective ht
  let hcv : Bij (fun a=>K a (v a)) := comp_bij p (fun b=>L b (t b)) p.bijective hc
  let Q:=reroot (double P P (BuildAlternating.build O K kL v hv hcv)) (.inl a)
  refine ⟨Q,?_⟩
  change sign (endPerm (reroot (double P P (BuildAlternating.build O K kL v hv hcv)) (.inl a)))=1
  rw [end_sign_formula,rho_sign]
  have h1 : asPerm (K (O.prev a)) (kL.1 _) = asPerm (L r) (hL.1 r) := by
    apply Equiv.ext
    intro b
    change L (p (O.prev a)) b=L r b
    rw [hr]
  have h2 : asPerm (K a) (kL.1 _) = asPerm (L s) (hL.1 s) := by
    apply Equiv.ext
    intro b
    change L (p a) b=L s b
    rw [hs]
  rw [h1,h2,hprod]
  change -(d * -d) = 1
  simp [Int.units_mul_self]

def toEquiv {A B:Type} (e:Iso A B) : A≃B := ⟨e.to,e.inv,e.left,e.right⟩

theorem relabel_sign {A B:Type} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]
    (e:Iso A B) (P:System A) : sign (endPerm (relabel e P))=sign (endPerm P) := by
  have E : endPerm (relabel e P)=((toEquiv e).symm.trans (endPerm P)).trans (toEquiv e) := by
    apply Equiv.ext
    intro a
    rfl
  rw [E,sign_symm_trans_trans]

theorem even_twice_odd (u:Nat) (hu:7≤u) (ho:u%2=1) (P:System (Fin u)) :
    ∃ Q:System (Fin (2*u)), sign (endPerm Q)=1 := by
  let q:=u-2
  have hq : 4<q:=by omega
  have hqo:q%2=1:=by omega
  have he:q+2=u:=by omega
  let e0:=compose (ofBij (lift (optionFin q).to) (lift_bij _ (toBij (optionFin q))))
    (optionFin (q+1))
  let e : Iso (Option (Option (Fin q))) (Fin u) := he ▸ e0
  let O:=IndexedCycle.indexed u (by omega) (symm e)
  let a : Option (Option (Fin q)):=none
  have ha : O.prev a≠a := by
    intro h
    have H:=O.right a
    rw [h] at H
    exact IndexedCycle.next_ne u (by omega) (symm e) a H
  obtain ⟨Q,hQ⟩:=even_system (relabel (symm e) P) a O ha
    (N2Latins.second hqo (by omega)) (N2Latins.second_latin hqo (by omega))
    (N2SecondTrans.colMap hq) (N2SecondTrans.colMap_bij hq)
    (N2SecondTrans.second_transversal hqo hq)
    none (some none) (some (some ⟨0,by omega⟩)) (by simp) (by simp) (by simp)
    (MixedSign.row_none_sign hqo (by omega)) (MixedSign.row_e_sign hqo (by omega))
  let d0:=compose (CycleEndpoint.sumIso e e) (sumFin u u)
  have E:u+u=2*u:=by omega
  let d:Iso (Sum (Option (Option (Fin q))) (Option (Option (Fin q)))) (Fin (2*u)):=E ▸ d0
  exact ⟨relabel d Q,(relabel_sign d Q).trans hQ⟩

end ChooseEven
#print axioms ChooseEven.even_twice_odd
#print axioms ChooseEven.even_system
