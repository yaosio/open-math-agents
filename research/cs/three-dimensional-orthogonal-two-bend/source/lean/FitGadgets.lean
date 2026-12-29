import K6Strong
import K7Strong
import K7Negative
import K7Complete
import FitTemplate
import Mathlib.Tactic

namespace FitGadgets
open OMA.S_e_topp46_3d_orth_2bend Finset OrthStretch

/-- A template after placement. Internal paths and vertices fit the stated
band and slab, and the designated terminal rays remain unobstructed. -/
def Placed {k : Nat} (G : SimpleGraph (Fin k)) (S : Finset (Fin k))
    (X : Fin k → Int) (Y Z : Int) (up : Fin k → Bool) : Prop :=
  ∃ (q : Fin k → Point) (r : Fin k → Fin k → Set Point),
    Drawing G q r ∧ (∀ v ∈ S, q v 0 = X v) ∧
    (∀ v, Y-15 ≤ q v 1 ∧ q v 1 ≤ Y+15 ∧ Z-15 ≤ q v 2 ∧ q v 2 ≤ Z+15) ∧
    (∀ u v z, z ∈ r u v → Y-15 ≤ z 1 ∧ z 1 ≤ Y+15 ∧ Z-15 ≤ z 2 ∧ z 2 ≤ Z+15) ∧
    ∀ v ∈ S, ∀ z : Point, z 0 = q v 0 → z 1 = q v 1 →
      (if up v then q v 2 ≤ z 2 else z 2 ≤ q v 2) →
      ∀ u w, u < w → G.Adj u w → z ∈ r u w → z = q v

def sixOrder (X : Fin 6 → Int) : Prop :=
  X 5 < X 1 ∧ X 1 < X 4 ∧ X 4 < X 3 ∧ X 3 < X 0 ∧ X 0 < X 2

lemma six_order_inj (X : Fin 6 → Int) (h : sixOrder X) : Function.Injective X := by
  intro u v e
  rcases h with ⟨h1,h2,h3,h4,h5⟩
  fin_cases u <;> fin_cases v <;> simp at * <;> omega

lemma six_order_same (X Y : Fin 6 → Int) (hX : sixOrder X) (hY : sixOrder Y) :
    ∀ u v, X u < X v → Y u < Y v := by
  intro u v h
  rcases hX with ⟨a,b,c,d,e⟩
  rcases hY with ⟨a',b',c',d',e'⟩
  fin_cases u <;> fin_cases v <;> simp at * <;> omega

theorem six (X : Fin 6 → Int) (Y Z : Int)
    (ord : sixOrder X) (gaps : ∀ u v, X u < X v → X u+30 ≤ X v) :
    Placed (⊤ : SimpleGraph (Fin 6)) univ X Y Z (fun v => decide (v < 3)) := by
  obtain ⟨p,c,d,pb,cb,drawing,axes,order,ray⟩ := K6Strong.complete_six_rays
  have po : sixOrder (fun v => p v 0) := order
  obtain ⟨f,hf,align⟩ := OrthFit.spaced_anchors p univ X (fun u _ => pb u 0)
    (fun u _ v _ eq => six_order_inj _ po eq) (fun u _ v _ lt => gaps u v (six_order_same _ _ po ord u v lt))
  have rr : ∀ v ∈ (univ : Finset (Fin 6)), ∀ z : Point, z 0 = p v 0 → z 1 = p v 1 →
      (if decide (v < 3) then p v 2 ≤ z 2 else z 2 ≤ p v 2) →
      ∀ u w, u < w → (⊤ : SimpleGraph (Fin 6)).Adj u w →
      z ∈ triple (p u) (c u w) (d u w) (p w) → z = p v := by
    intro v _ z hx hy hz u w uw _ mem
    exact ray v z hx hy (by simpa using hz) u w uw mem
  obtain ⟨q,r,dd,xx,bb,br,rc⟩ := OrthFit.fit (⊤ : SimpleGraph (Fin 6)) p c d f Y Z hf pb cb drawing axes univ _ rr
  exact ⟨q,r,dd,fun v hv => (xx v).trans (align v hv),bb,br,rc⟩

def sevenTerminals : Finset (Fin 7) := {3,4}
lemma mem_seven (v : Fin 7) : v ∈ sevenTerminals ↔ v = 3 ∨ v = 4 := by simp [sevenTerminals]

theorem seven (X : Fin 7 → Int) (Y Z : Int) (up : Bool)
    (gaps : X 3+30 ≤ X 4) : Placed K7Strong.missing sevenTerminals X Y Z (fun _ => up) := by
  have template : ∃ (p : Fin 7 → Point) (c d : Fin 7 → Fin 7 → Point),
    (∀ u i, -15 ≤ p u i ∧ p u i ≤ 15) ∧
    (∀ u v i, -15 ≤ c u v i ∧ c u v i ≤ 15 ∧ -15 ≤ d u v i ∧ d u v i ≤ 15) ∧
    Drawing K7Strong.missing p (fun u v => OrthStretch.triple (p u) (c u v) (d u v) (p v)) ∧
    (∀ u v, u < v → K7Strong.missing.Adj u v → ∃ i j k, Along (p u) (c u v) i ∧
      Along (c u v) (d u v) j ∧ Along (d u v) (p v) k ∧ i ≠ j ∧ j ≠ k ∧
      Disjoint (segment (p u) (c u v)) (segment (d u v) (p v))) ∧ p 3 0 < p 4 0 ∧
    ∀ v : Fin 7, v = 3 ∨ v = 4 → ∀ z : Point, z 0 = p v 0 → z 1 = p v 1 →
      (if up then p v 2 ≤ z 2 else z 2 ≤ p v 2) →
      ∀ u w, u < w → K7Strong.missing.Adj u w → z ∈ triple (p u) (c u w) (d u w) (p w) → z = p v := by
    cases up
    · exact K7Negative.two_terminal_rays
    · exact K7Strong.two_terminal_rays
  obtain ⟨p,c,d,pb,cb,drawing,axes,ord,ray⟩ := template
  have inj : ∀ u ∈ sevenTerminals, ∀ v ∈ sevenTerminals, p u 0 = p v 0 → u = v := by
    intro u hu v hv eq
    rcases (mem_seven u).mp hu with rfl|rfl <;> rcases (mem_seven v).mp hv with rfl|rfl
    all_goals first | rfl | omega
  have horder : ∀ u ∈ sevenTerminals, ∀ v ∈ sevenTerminals, p u 0 < p v 0 → X u+30 ≤ X v := by
    intro u hu v hv lt
    rcases (mem_seven u).mp hu with rfl|rfl <;> rcases (mem_seven v).mp hv with rfl|rfl <;> omega
  obtain ⟨f,hf,align⟩ := OrthFit.spaced_anchors p sevenTerminals X (fun u _ => pb u 0) inj horder
  obtain ⟨q,r,dd,xx,bb,br,rc⟩ := OrthFit.fit K7Strong.missing p c d f Y Z hf pb cb drawing axes sevenTerminals (fun _ => up)
    (fun v hv z hx hy hz => ray v ((mem_seven v).mp hv) z hx hy hz)
  exact ⟨q,r,dd,fun v hv => (xx v).trans (align v hv),bb,br,rc⟩

theorem complete (Y Z : Int) : Placed (⊤ : SimpleGraph (Fin 7)) ∅ (fun _ => 0) Y Z (fun _ => true) := by
  obtain ⟨p,c,d,pb,cb,drawing,axes⟩ := K7Complete.complete_seven
  obtain ⟨q,r,dd,xx,bb,br,rc⟩ := OrthFit.fit (⊤ : SimpleGraph (Fin 7)) p c d id Y Z strictMono_id pb cb drawing axes ∅ (fun _ => true)
    (fun _ hv => (notMem_empty _ hv).elim)
  exact ⟨q,r,dd,by simp,bb,br,rc⟩

#print axioms six
#print axioms seven
#print axioms complete
end FitGadgets
