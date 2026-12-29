import SlotOrder
import FitGadgets
import Mathlib.Tactic

namespace OrthRelabel
open OrthSlot

theorem six (X : Fin 6 → Int) (sgn : Fin 6 → Bool) (color : Fin 6 → Fin 3)
    (out : Fin 6 → Bool) (injX : Function.Injective X)
    (inj : Function.Injective (fun v => (color v,out v)))
    (opposite : ∀ u v, color u = color v → out u ≠ out v → sgn u ≠ sgn v)
    (groupOrder : ∀ u v, group (color u) < group (color v) → X u < X v)
    (signOrder : ∀ u v, group (color u) = group (color v) →
      sgn u = false → sgn v = true → X u < X v) :
    ∃ e : Equiv.Perm (Fin 6), FitGadgets.sixOrder (X ∘ e) ∧
      ∀ v, sgn (e v) = decide (v < 3) := by
  classical
  let p : Fin 6 ≃ Fin 3 × Bool := Equiv.ofBijective (fun v => (color v,out v))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by decide⟩)
  have col (f : Fin 3) (b : Bool) : color (p.symm (f,b)) = f :=
    congrArg Prod.fst (p.apply_symm_apply (f,b))
  have ou (f : Fin 3) (b : Bool) : out (p.symm (f,b)) = b :=
    congrArg Prod.snd (p.apply_symm_apply (f,b))
  have slots (f : Fin 3) : ∃ u v, color u = f ∧ color v = f ∧ sgn u = false ∧ sgn v = true := by
    let a := p.symm (f,false)
    let b := p.symm (f,true)
    have ne : sgn a ≠ sgn b := opposite a b ((col f false).trans (col f true).symm)
      (by change out (p.symm (f,false)) ≠ out (p.symm (f,true)); rw [ou,ou]; decide)
    cases ha : sgn a <;> cases hb : sgn b
    · exact (ne (ha.trans hb.symm)).elim
    · exact ⟨a,b,col f false,col f true,ha,hb⟩
    · exact ⟨b,a,col f true,col f false,hb,ha⟩
    · exact (ne (ha.trans hb.symm)).elim
  choose N P hN hP sN sP using slots
  let nl := if X (N 1) < X (N 2) then N 1 else N 2
  let nh := if X (N 1) < X (N 2) then N 2 else N 1
  let pl := if X (P 1) < X (P 2) then P 1 else P 2
  let ph := if X (P 1) < X (P 2) then P 2 else P 1
  have nlt : X nl < X nh := by
    dsimp [nl,nh]
    split_ifs with h
    · exact h
    · apply lt_of_le_of_ne (le_of_not_gt h)
      intro eq
      have hc := congrArg color (injX eq)
      rw [hN,hN] at hc
      exact (by decide : (2 : Fin 3) ≠ 1) hc
  have plt : X pl < X ph := by
    dsimp [pl,ph]
    split_ifs with h
    · exact h
    · apply lt_of_le_of_ne (le_of_not_gt h)
      intro eq
      have hc := congrArg color (injX eq)
      rw [hP,hP] at hc
      exact (by decide : (2 : Fin 3) ≠ 1) hc
  have gn0 : group (color (N 0)) = 0 := by rw [hN]; rfl
  have gp0 : group (color (P 0)) = 0 := by rw [hP]; rfl
  have gnl : group (color nl) = 1 := by
    dsimp [nl]; split <;> rw [hN] <;> rfl
  have gnh : group (color nh) = 1 := by
    dsimp [nh]; split <;> rw [hN] <;> rfl
  have gpl : group (color pl) = 1 := by
    dsimp [pl]; split <;> rw [hP] <;> rfl
  have gph : group (color ph) = 1 := by
    dsimp [ph]; split <;> rw [hP] <;> rfl
  have snl : sgn nl = false := by dsimp [nl]; split <;> exact sN _
  have snh : sgn nh = false := by dsimp [nh]; split <;> exact sN _
  have spl : sgn pl = true := by dsimp [pl]; split <;> exact sP _
  have sph : sgn ph = true := by dsimp [ph]; split <;> exact sP _
  have a : X (N 0) < X (P 0) := signOrder _ _ (gn0.trans gp0.symm) (sN _) (sP _)
  have b : X (P 0) < X nl := groupOrder _ _ (by rw [gp0,gnl]; decide)
  have c : X nh < X pl := signOrder _ _ (gnh.trans gpl.symm) snh spl
  let f : Fin 6 → Fin 6 := ![pl,P 0,ph,nh,nl,N 0]
  have ord : FitGadgets.sixOrder (X ∘ f) := ⟨a,b,nlt,c,plt⟩
  have fi : Function.Injective f := fun u v h =>
    FitGadgets.six_order_inj _ ord (congrArg X h)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fi,rfl⟩)
  refine ⟨e,ord,?_⟩
  intro v
  fin_cases v
  · exact spl
  · exact sP 0
  · exact sph
  · exact snh
  · exact snl
  · exact sN 0

theorem seven (X : Fin 7 → Int) (ne : X 3 ≠ X 4) :
    ∃ e : Equiv.Perm (Fin 7), X (e 3) < X (e 4) ∧
      (∀ u v, K7Strong.missing.Adj (e u) (e v) ↔ K7Strong.missing.Adj u v) ∧
      (∀ v, (e v = 3 ∨ e v = 4) ↔ v = 3 ∨ v = 4) := by
  by_cases h : X 3 < X 4
  · exact ⟨Equiv.refl _,h,fun _ _ => Iff.rfl,fun _ => Iff.rfl⟩
  · let e := Equiv.swap (3 : Fin 7) 4
    have es : e 3 = 4 ∧ e 4 = 3 := by decide
    refine ⟨e,?_,?_,?_⟩
    · rw [es.1,es.2]
      exact lt_of_le_of_ne (le_of_not_gt h) ne.symm
    · simp only [K7Strong.missing]
      decide +kernel
    · decide +kernel

#print axioms six
#print axioms seven
end OrthRelabel
