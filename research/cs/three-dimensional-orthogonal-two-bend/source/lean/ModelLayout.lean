import LabelBlocks
import PortModel
import RelabelSlots
import Assemble
import Mathlib.Tactic

namespace ModelLayout
open OrthLabel OrthPortModel OrthWiring PortFactors FitGadgets OrthAssemble
open OMA.S_e_topp46_3d_orth_2bend
open Finset
variable {n : Nat} {G : SimpleGraph (Fin n)} (L : Model G)

abbrev P := Ports (sixCount L) (nearCount L)
noncomputable def vx (X : P L → Int) (v : Fin n) : Int := by
  classical
  exact if h : isTerminal L v then X ((portEq L).symm ⟨v,h⟩) else 0
noncomputable def vs (s : P L → Bool) (v : Fin n) : Bool := by
  classical
  exact if h : isTerminal L v then s ((portEq L).symm ⟨v,h⟩) else false

lemma vx_port (X : P L → Int) (p : P L) : vx L X (ver L p).val = X p := by
  have h := (ver L p).property
  simp only [vx,dif_pos h]
  change X ((portEq L).symm (portEq L p)) = X p
  rw [Equiv.symm_apply_apply]

lemma vs_port (s : P L → Bool) (p : P L) : vs L s (ver L p).val = s p := by
  have h := (ver L p).property
  simp only [vs,dif_pos h]
  change s ((portEq L).symm (portEq L p)) = s p
  rw [Equiv.symm_apply_apply]

/-- Placed templates only inspect the key and sign at terminal slots. -/
lemma placed_congr {k : Nat} {H : SimpleGraph (Fin k)} {S : Finset (Fin k)}
    {X X' : Fin k → Int} {Y Z : Int} {s s' : Fin k → Bool}
    (h : Placed H S X Y Z s)
    (ex : ∀ i ∈ S, X i = X' i) (es : ∀ i ∈ S, s i = s' i) :
    Placed H S X' Y Z s' := by
  obtain ⟨q,r,d,hx,b,p,ray⟩ := h
  refine ⟨q,r,d,fun i hi => (hx i hi).trans (ex i hi),b,p,?_⟩
  intro v hv z hx hy hz
  exact ray v hv z hx hy (by rwa [es v hv])

/-- The only remaining local relabelings are permutations of the six-clique
or the swap of the two missing-edge terminals. -/
structure Plan (b : Fin L.m) (kind : Kind) (X : Fin n → Int) (sg : Fin n → Bool) (Y Z : Int) where
  lab : {v : Fin n // L.blk v = b} ≃ Fin kind.size
  adj : ∀ u v, G.Adj u.val v.val → kind.shape.Adj (lab u) (lab v)
  term : ∀ v w, L.blk v = b → L.blk w ≠ b → G.Adj v w →
    ∀ hv : L.blk v = b, lab ⟨v,hv⟩ ∈ kind.terminals
  fitted : Placed kind.shape kind.terminals (fun i => X (lab.symm i).val) Y Z (fun i => sg (lab.symm i).val)

variable (M : Equiv.Perm (P L)) (external : ∀ x, M x ≠ x → block (M x) ≠ block x)
variable (X : P L → Int) (s : P L → Bool) (c : Port (sixCount L) → Fin 3) (out : Port (sixCount L) → Bool)
variable (uniq : ∀ x y, X x = X y → x = y ∨ x = M y)
variable (spacing : ∀ x y, X x < X y → X x+30 ≤ X y)
variable (slots : ∀ x y : Port (sixCount L), x.1 = y.1 → c x = c y → out x = out y → x = y)
variable (grp : ∀ x y : Port (sixCount L), x.1 = y.1 → OrthSlot.group (c x) < OrthSlot.group (c y) → X (.inl x) < X (.inl y))
variable (ord : ∀ x y : Port (sixCount L), x.1 = y.1 → OrthSlot.group (c x) = OrthSlot.group (c y) →
        s (.inl x) = false → s (.inl y)=true → X (.inl x) < X (.inl y))
variable (opp : ∀ x y : Port (sixCount L), x.1 = y.1 → c x = c y → out x ≠ out y → s (.inl x) ≠ s (.inl y))
variable (near_sign : ∀ v, s (.inr (v,true)) = s (.inr (v,false)))

include external uniq in
lemma within_inj {x y : P L} (same : block x = block y) (eq : X x = X y) : x=y := by
  rcases uniq x y eq with a|a
  · exact a
  · by_contra ne
    have h : M y ≠ y := a ▸ ne
    exact external y h (a.symm ▸ same)

include external uniq spacing slots grp ord opp in
theorem sixPlan (b : Six L) (Y Z : Int) :
    Nonempty (Plan L b.val Kind.six (vx L X) (vs L s) Y Z) := by
  classical
  let port (i : Fin 6) : Port (sixCount L) := (sixEq L b,sixIx.symm i)
  let Xi (i : Fin 6) := X (.inl (port i))
  let Si (i : Fin 6) := s (.inl (port i))
  let Ci (i : Fin 6) := c (port i)
  let Oi (i : Fin 6) := out (port i)
  have pi : Function.Injective port := by
    intro i j h
    exact sixIx.symm.injective (congrArg Prod.snd h)
  have xi : Function.Injective Xi := by
    intro i j h
    apply pi
    exact Sum.inl.inj (within_inj L M external X uniq (show block (.inl (port i)) = block (.inl (port j)) from rfl) h)
  have cs : Function.Injective (fun i => (Ci i,Oi i)) := by
    intro i j h
    exact pi (slots _ _ rfl (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨e,eo,es⟩ := OrthRelabel.six Xi Si Ci Oi xi cs
    (fun u v a d => opp _ _ rfl a d) (fun u v h => grp _ _ rfl h) (fun u v a d g => ord _ _ rfl a d g)
  let lab := (labSix L b).trans e.symm
  have xx (i : Fin 6) : vx L X (lab.symm i).val = Xi (e i) := by
    change vx L X ((labSix L b).symm (e i)).val = Xi (e i)
    rw [← six_var L b (e i),vx_port]
  have ss (i : Fin 6) : vs L s (lab.symm i).val = Si (e i) := by
    change vs L s ((labSix L b).symm (e i)).val = Si (e i)
    rw [← six_var L b (e i),vs_port]
  have fitted := FitGadgets.six (Xi ∘ e) Y Z eo (fun u v h => spacing _ _ h)
  refine ⟨⟨lab,?_,?_,placed_congr fitted (fun i _ => (xx i).symm) (fun i _ => ((ss i).trans (es i)).symm)⟩⟩
  · intro u v h
    exact show lab u ≠ lab v from fun eq => h.ne (congrArg Subtype.val (lab.injective eq))
  · simp [Kind.terminals]

include external uniq spacing near_sign in
theorem nearPlan (b : Near L) (Y Z : Int) :
    Nonempty (Plan L b.val Kind.missing (vx L X) (vs L s) Y Z) := by
  classical
  let Xi (i : Fin 7) := vx L X ((labNear L b).symm i).val
  let Si (i : Fin 7) := vs L s ((labNear L b).symm i).val
  have xx (i : Bool) : Xi (nearIx i).val = X (.inr (nearEq L b,i)) := by
    change vx L X ((labNear L b).symm (nearIx i).val).val = _
    rw [← near_var L b (nearIx i),Equiv.symm_apply_apply,vx_port]
  have ss (i : Bool) : Si (nearIx i).val = s (.inr (nearEq L b,i)) := by
    change vs L s ((labNear L b).symm (nearIx i).val).val = _
    rw [← near_var L b (nearIx i),Equiv.symm_apply_apply,vs_port]
  have xx3 : Xi 3 = X (.inr (nearEq L b,false)) := xx false
  have xx4 : Xi 4 = X (.inr (nearEq L b,true)) := xx true
  have ss3 : Si 3 = s (.inr (nearEq L b,false)) := ss false
  have ss4 : Si 4 = s (.inr (nearEq L b,true)) := ss true
  have ne : Xi 3 ≠ Xi 4 := by
    intro h
    rw [xx3,xx4] at h
    have q := within_inj L M external X uniq (show block (.inr (nearEq L b,false)) = block (.inr (nearEq L b,true)) from rfl) h
    exact Bool.noConfusion (congrArg Prod.snd (Sum.inr.inj q))
  obtain ⟨e,eo,ea,et⟩ := OrthRelabel.seven Xi ne
  let lab := (labNear L b).trans e.symm
  have sx : Si 3 = Si 4 := by rw [ss3,ss4,near_sign]
  have e3 : e 3=3 ∨ e 3=4 := (et 3).mpr (Or.inl rfl)
  have e4 : e 4=3 ∨ e 4=4 := (et 4).mpr (Or.inr rfl)
  have keygap : Xi (e 3)+30 ≤ Xi (e 4) := by
    rcases e3 with h|h <;> rcases e4 with j|j
    · rw [h,j] at eo; omega
    · rw [h,j,xx3,xx4] at eo ⊢; exact spacing _ _ eo
    · rw [h,j,xx3,xx4] at eo ⊢; exact spacing _ _ eo
    · rw [h,j] at eo; omega
  have fitted := FitGadgets.seven (Xi ∘ e) Y Z (Si 3) keygap
  have pb : ∀ i ∈ ({3,4} : Finset (Fin 7)), Si (e i)=Si 3 := by
    intro i hi
    have h : i=3 ∨ i=4 := by
      change i ∈ ({3,4}:Finset (Fin 7)) at hi
      simpa only [mem_insert,mem_singleton] using hi
    rcases (et i).mpr h with q|q
    · rw [q]
    · rw [q,sx]
  refine ⟨⟨lab,?_,?_,placed_congr fitted (by intro i hi; rfl) (fun i hi => (pb i hi).symm)⟩⟩
  · intro u v adj
    have base : K7Strong.missing.Adj (labNear L b u) (labNear L b v) := by
      have h := (L.adj b u v).mp adj
      have aux (K : Kind) (eq : K = Kind.missing) (i j : Fin K.size) :
        K.shape.Adj i j → K7Strong.missing.Adj (finCongr (congrArg Kind.size eq) i) (finCongr (congrArg Kind.size eq) j) := by subst K; exact id
      exact aux _ b.property _ _ h
    have h := (ea (lab u) (lab v)).mp (by simpa [lab] using base)
    exact h
  · intro v w hv hw adj h
    have tm : isTerminal L v := L.terminal v w (by rw [hv]; exact hw.symm) adj
    have tm' := (near_term L b ⟨v,h⟩).mp tm
    change e.symm (labNear L b ⟨v,h⟩) ∈ ({3,4}:Finset (Fin 7))
    change labNear L b ⟨v,h⟩ ∈ ({3,4}:Finset (Fin 7)) at tm'
    rw [show ∀ i : Fin 7, i ∈ ({3,4}:Finset (Fin 7)) ↔ i=3∨i=4 by intro i; simp only [mem_insert,mem_singleton]] at *
    exact (et (e.symm (labNear L b ⟨v,h⟩))).mp (by simpa using tm')

theorem completePlan (b : Fin L.m) (h : L.kind b = Kind.seven) (Y Z : Int) :
    Nonempty (Plan L b Kind.seven (vx L X) (vs L s) Y Z) := by
  classical
  let lab : {v : Fin n // L.blk v = b} ≃ Fin 7 := (L.lab b).trans (finCongr (congrArg Kind.size h))
  refine ⟨⟨lab,?_,?_,placed_congr (FitGadgets.complete Y Z) (fun i hi => (notMem_empty i hi).elim) (fun i hi => (notMem_empty i hi).elim)⟩⟩
  · intro u v adj
    exact show lab u ≠ lab v from fun eq => adj.ne (congrArg Subtype.val (lab.injective eq))
  · intro v w hv hw adj hv'
    have tm : isTerminal L v := L.terminal v w (by rw [hv]; exact hw.symm) adj
    exact False.elim (seven_none _ h _ ((term_at L hv).mp tm))

include external uniq spacing slots grp ord opp near_sign in
theorem plans (Y Z : Fin L.m → Int) : ∀ b, Nonempty (Plan L b (L.kind b) (vx L X) (vs L s) (Y b) (Z b)) := by
  intro b
  cases h : L.kind b
  · exact sixPlan L M external X s c out uniq spacing slots grp ord opp ⟨b,h⟩ (Y b) (Z b)
  · exact completePlan L X s b h (Y b) (Z b)
  · exact nearPlan L M external X s uniq spacing near_sign ⟨b,h⟩ (Y b) (Z b)

#print axioms plans
end ModelLayout
