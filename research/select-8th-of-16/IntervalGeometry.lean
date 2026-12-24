import LB.Tree
namespace LB
open Finset
variable {α:Type*} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 200000000

/-- Three blocks: 0 = lower, 1 = antichain middle, 2 = upper.
The monotone labeling enforces both required down-sets. -/
def IntervalBlocks (P:SPO α) (s:α→Fin 3):Prop :=
  ∀ u v,P.lt u v→s u≤s v ∧ ¬(s u=1 ∧ s v=1)

theorem intervalBlocks_add {P:SPO α} {s:α→Fin 3} {x y:α}
    (h:IntervalBlocks P s) (hrel:¬P.le y x)
    (hxy:s x≤s y) (hm:¬(s x=1∧s y=1)):
    IntervalBlocks (P.add x y) s := by
  intro u v huv
  rcases (P.add_lt_iff hrel).1 huv with hp|⟨hux,hyv⟩
  · exact h u v hp
  have hu:s u≤s x:=by
    rcases hux with rfl|hh
    · exact le_rfl
    · exact (h u x hh).1
  have hv:s y≤s v:=by
    rcases hyv with rfl|hh
    · exact le_rfl
    · exact (h y v hh).1
  refine ⟨hu.trans (hxy.trans hv),?_⟩
  rintro ⟨h1,h2⟩
  apply hm
  exact ⟨le_antisymm (hxy.trans (hv.trans_eq h2)) (h1 ▸ hu),
    le_antisymm (hv.trans_eq h2) ((h1 ▸ hu).trans hxy)⟩

def moveInterval (s:α→Fin 3) (x y:α) (b:Fin 3):α→Fin 3 :=
  fun z=>if z=x ∨ z=y then b else s z

/-- An antichain has no edge between the two moved vertices. Every
predecessor of either middle vertex is lower, and every successor upper.
Thus moving both to either extreme does not violate interval geometry. -/
theorem intervalBlocks_move {P:SPO α} {s:α→Fin 3} {x y:α} {b:Fin 3}
    (h:IntervalBlocks P s) (hx:s x=1) (hy:s y=1) (hb:b=0∨b=2):
    IntervalBlocks P (moveInterval s x y b) := by
  intro u v huv
  have hp:=h u v huv
  have hh (z:α) (hz:z=x∨z=y):s z=1:=by rcases hz with rfl|rfl <;> assumption
  unfold moveInterval
  split
  next hu =>
    split
    next hv => exact False.elim (hp.2 ⟨hh u hu,hh v hv⟩)
    next hv =>
      have hsu:=hh u hu
      have hv2:s v=2:=by
        have hge: (1:Fin 3)≤s v:=hsu ▸ hp.1
        have hne:s v≠1:=fun he=>hp.2 ⟨hsu,he⟩
        omega
      rw [hv2]
      rcases hb with rfl|rfl <;> decide
  next hu =>
    split
    next hv =>
      have hsv:=hh v hv
      have hu0:s u=0:=by
        have hle:s u≤(1:Fin 3):=hsv ▸ hp.1
        have hne:s u≠1:=fun he=>hp.2 ⟨he,hsv⟩
        omega
      rw [hu0]
      rcases hb with rfl|rfl <;> decide
    next hv=>exact hp

theorem intervalBlocks_move_both {P:SPO α} {s:α→Fin 3} {x y:α} {b:Fin 3}
    (h:IntervalBlocks P s) (hx:s x=1) (hy:s y=1) (hb:b=0∨b=2)
    (hxy:¬P.le y x) (hyx:¬P.le x y):
    IntervalBlocks (P.add x y) (moveInterval s x y b) ∧
    IntervalBlocks (P.add y x) (moveInterval s x y b) := by
  have hg:=intervalBlocks_move h hx hy hb
  have hm1:moveInterval s x y b x=b:=by simp [moveInterval]
  have hm2:moveInterval s x y b y=b:=by simp [moveInterval]
  constructor
  · apply intervalBlocks_add hg hxy
    · rw [hm1,hm2]
    · rw [hm1,hm2]
      rcases hb with rfl|rfl <;> decide
  · apply intervalBlocks_add hg hyx
    · rw [hm1,hm2]
    · rw [hm1,hm2]
      rcases hb with rfl|rfl <;> decide

#print axioms intervalBlocks_add
#print axioms intervalBlocks_move_both
end LB
