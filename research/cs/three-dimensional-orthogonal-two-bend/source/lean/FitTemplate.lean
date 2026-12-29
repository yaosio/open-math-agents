import Stretch
import IntStretch
import Mathlib.Tactic

namespace OrthFit
open OMA.S_e_topp46_3d_orth_2bend OrthStretch Finset
local notation "seg" => OMA.S_e_topp46_3d_orth_2bend.segment

/-- Fit finite terminal anchors, with nonshrinking gaps, by a strictly
increasing horizontal coordinate change. The only relevant template
coordinates are the finite terminal x values. -/
theorem anchors {k : Nat} (p : Fin k → Point) (S : Finset (Fin k)) (X : Fin k → Int)
    (inj : ∀ u ∈ S, ∀ v ∈ S, p u 0 = p v 0 → u = v)
    (order : ∀ u ∈ S, ∀ v ∈ S, p u 0 ≤ p v 0 → X u - p u 0 ≤ X v - p v 0) :
    ∃ f : Int → Int, StrictMono f ∧ ∀ u ∈ S, f (p u 0) = X u := by
  classical
  let A := S.image (fun v => p v 0)
  let tgt (x : Int) : Int := if h : ∃ v ∈ S, p v 0 = x then X h.choose else 0
  have at_anchor (u : Fin k) (hu : u ∈ S) : tgt (p u 0) = X u := by
    have h : ∃ v ∈ S, p v 0 = p u 0 := ⟨u,hu,rfl⟩
    simp only [tgt,dif_pos h]
    rw [inj _ h.choose_spec.1 u hu h.choose_spec.2]
  have ord : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → tgt a - a ≤ tgt b - b := by
    intro a ha b hb le
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    rw [at_anchor u hu,at_anchor v hv]
    exact order u hu v hv le
  obtain ⟨f,mono,hf⟩ := IntStretch.extend A tgt ord
  exact ⟨f,mono,fun u hu => (hf (p u 0) (mem_image.mpr ⟨u,hu,rfl⟩)).trans (at_anchor u hu)⟩

/-- If all anchor coordinates lie in [-15,15], spacing the desired
coordinates by 30 automatically suffices for the nonshrinking condition. -/
theorem spaced_anchors {k : Nat} (p : Fin k → Point) (S : Finset (Fin k)) (X : Fin k → Int)
    (bound : ∀ u ∈ S, -15 ≤ p u 0 ∧ p u 0 ≤ 15)
    (inj : ∀ u ∈ S, ∀ v ∈ S, p u 0 = p v 0 → u = v)
    (order : ∀ u ∈ S, ∀ v ∈ S, p u 0 < p v 0 → X u + 30 ≤ X v) :
    ∃ f : Int → Int, StrictMono f ∧ ∀ u ∈ S, f (p u 0) = X u := by
  apply anchors p S X inj
  intro u hu v hv le
  rcases lt_or_eq_of_le le with h|h
  · have a := bound u hu
    have b := bound v hv
    have q := order u hu v hv h
    omega
  · have eq := inj u hu v hv h
    subst v
    exact le_rfl

/-- Translation on y and z, and an arbitrary strict horizontal stretch. -/
def transform (f : Int → Int) (Y Z : Int) (i : Fin 3) : Int → Int :=
  if i = 0 then f else if i = 1 then (fun x => x+Y) else (fun x => x+Z)
lemma transform_mono (f : Int → Int) (Y Z : Int) (h : StrictMono f) :
    ∀ i, StrictMono (transform f Y Z i) := by
  intro i
  fin_cases i
  · simpa [transform] using h
  · intro a b ab
    simp [transform]
    omega
  · intro a b ab
    simp [transform]
    omega

/-- Fitted three-link templates lie inside their y band and z slab; every
specified signed ray remains clear over the entire integer lattice. -/
theorem fit {k : Nat} (G : SimpleGraph (Fin k)) (p : Fin k → Point)
    (c d : Fin k → Fin k → Point) (f : Int → Int) (Y Z : Int)
    (hf : StrictMono f)
    (pb : ∀ u i, -15 ≤ p u i ∧ p u i ≤ 15)
    (cb : ∀ u v i, -15 ≤ c u v i ∧ c u v i ≤ 15 ∧ -15 ≤ d u v i ∧ d u v i ≤ 15)
    (drawing : Drawing G p (fun u v => triple (p u) (c u v) (d u v) (p v)))
    (axes : ∀ u v, u < v → G.Adj u v → ∃ i j k,
      Along (p u) (c u v) i ∧ Along (c u v) (d u v) j ∧ Along (d u v) (p v) k ∧
      i ≠ j ∧ j ≠ k ∧ Disjoint (seg (p u) (c u v)) (seg (d u v) (p v)))
    (S : Finset (Fin k)) (up : Fin k → Bool)
    (ray : ∀ v ∈ S, ∀ z : Point, z 0 = p v 0 → z 1 = p v 1 →
      (if up v then p v 2 ≤ z 2 else z 2 ≤ p v 2) →
      ∀ u w, u < w → G.Adj u w → z ∈ triple (p u) (c u w) (d u w) (p w) → z = p v) :
    ∃ (q : Fin k → Point) (r : Fin k → Fin k → Set Point),
      Drawing G q r ∧ (∀ v, q v 0 = f (p v 0)) ∧
      (∀ v, Y-15 ≤ q v 1 ∧ q v 1 ≤ Y+15 ∧ Z-15 ≤ q v 2 ∧ q v 2 ≤ Z+15) ∧
      (∀ u v z, z ∈ r u v → Y-15 ≤ z 1 ∧ z 1 ≤ Y+15 ∧ Z-15 ≤ z 2 ∧ z 2 ≤ Z+15) ∧
      ∀ v ∈ S, ∀ z : Point, z 0 = q v 0 → z 1 = q v 1 →
      (if up v then q v 2 ≤ z 2 else z 2 ≤ q v 2) →
      ∀ u w, u < w → G.Adj u w → z ∈ r u w → z = q v := by
  let F := transform f Y Z
  have mono := transform_mono f Y Z hf
  let q := fun v => pt F (p v)
  let r := fun u v => triple (pt F (p u)) (pt F (c u v)) (pt F (d u v)) (pt F (p v))
  refine ⟨q,r,drawing_map F mono p c d drawing axes,?_,?_,?_,?_⟩
  · intro v
    simp [q,pt,F,transform]
  · intro v
    have h1 := pb v 1
    have h2 := pb v 2
    simp [q,pt,F,transform]
    omega
  · intro u v z hz
    have box {a b : Point} (a1 : -15 ≤ a 1 ∧ a 1 ≤ 15) (a2 : -15 ≤ a 2 ∧ a 2 ≤ 15)
        (b1 : -15 ≤ b 1 ∧ b 1 ≤ 15) (b2 : -15 ≤ b 2 ∧ b 2 ≤ 15)
        (hmem : z ∈ seg (pt F a) (pt F b)) :
        Y-15 ≤ z 1 ∧ z 1 ≤ Y+15 ∧ Z-15 ≤ z 2 ∧ z 2 ≤ Z+15 := by
      have aa := hmem 1
      have bb := hmem 2
      change min (a 1+Y) (b 1+Y) ≤ z 1 ∧ z 1 ≤ max (a 1+Y) (b 1+Y) at aa
      change min (a 2+Z) (b 2+Z) ≤ z 2 ∧ z 2 ≤ max (a 2+Z) (b 2+Z) at bb
      omega
    rcases hz with (h|h)|h
    · exact box (pb u 1) (pb u 2) ⟨(cb u v 1).1,(cb u v 1).2.1⟩
        ⟨(cb u v 2).1,(cb u v 2).2.1⟩ h
    · exact box ⟨(cb u v 1).1,(cb u v 1).2.1⟩ ⟨(cb u v 2).1,(cb u v 2).2.1⟩
        (cb u v 1).2.2 (cb u v 2).2.2 h
    · exact box (cb u v 1).2.2 (cb u v 2).2.2 (pb v 1) (pb v 2) h
  · intro v hv z hx hy hz u w uw adj mem
    exact triple_ray_map F mono (up v) (fun a ax ay az am => ray v hv a ax ay az u w uw adj am) hx hy hz mem

#print axioms anchors
#print axioms spaced_anchors
#print axioms fit
end OrthFit
