import SwapSymmetrization

namespace OMA.S_path_query_determinacy_union_views

def Shared {m : ℕ} (E F : Fin m → Fin m → Prop) (a : ℕ) : Prop :=
  ∀ u v, Walk E a u v ↔ Walk F a u v

lemma walk_add_iff {m : ℕ} (E : Fin m → Fin m → Prop) (a b : ℕ) (u v : Fin m) :
    Walk E (a+b) u v ↔ ∃ w, Walk E a u w ∧ Walk E b w v := by
  induction a generalizing u with
  | zero => simp [Walk]
  | succ a ih =>
    rw [Nat.succ_add, Walk]
    constructor
    · rintro ⟨x, hx, hp⟩
      obtain ⟨w, hw, hv⟩ := (ih x).mp hp
      exact ⟨w, ⟨x, hx, hw⟩, hv⟩
    · rintro ⟨w, hw, hv⟩
      obtain ⟨x, hx, hp⟩ := hw
      exact ⟨x, hx, (ih x).mpr ⟨w, hp, hv⟩⟩

theorem shared_add {m : ℕ} {E F : Fin m → Fin m → Prop} {a b : ℕ}
    (ha : Shared E F a) (hb : Shared E F b) : Shared E F (a+b) := by
  intro u v
  rw [walk_add_iff, walk_add_iff]
  constructor
  · rintro ⟨w, h₁, h₂⟩; exact ⟨w, (ha u w).mp h₁, (hb w v).mp h₂⟩
  · rintro ⟨w, h₁, h₂⟩; exact ⟨w, (ha u w).mpr h₁, (hb w v).mpr h₂⟩

theorem shared_mul {m : ℕ} {E F : Fin m → Fin m → Prop} {a : ℕ}
    (ha : Shared E F a) (t : ℕ) : Shared E F (a*t) := by
  induction t with
  | zero => intro u v; simp [Walk]
  | succ t ih => rw [Nat.mul_succ]; exact shared_add ih ha

/-- A discrepant whole walk forces every segment with shared prefix and suffix
to disagree in the other graph. -/
theorem discrepancy_segment {m : ℕ} {E F : Fin m → Fin m → Prop} {a l b : ℕ}
    (ha : Shared E F a) (hb : Shared E F b) {s u v t : Fin m}
    (hprefix : Walk E a s u) (hsuffix : Walk E b v t)
    (hneg : ¬ Walk F (a+l+b) s t) : ¬ Walk F l u v := by
  intro hseg
  apply hneg
  exact (walk_add_iff F (a+l) b s t).mpr
     ⟨v, (walk_add_iff F a l s v).mpr ⟨u, (ha s u).mp hprefix, hseg⟩,
      (hb v t).mp hsuffix⟩

/-- A two-length view forces its other length when the first disagrees. -/
theorem forced_shadow {m : ℕ} {E F : Fin m → Fin m → Prop} {l j : ℕ}
    (hv : ∀ u v, query E [l,j] u v ↔ query F [l,j] u v) {u v : Fin m}
    (hpos : Walk E l u v) (hneg : ¬ Walk F l u v) : Walk F j u v := by
  have hq : query E [l,j] u v := ⟨l, by simp, hpos⟩
  obtain ⟨d, hd, hwalk⟩ := (hv u v).mp hq
  simp at hd
  rcases hd with rfl | rfl
  · exact (hneg hwalk).elim
  · exact hwalk

/-- Shadow propagation through a common suffix. -/
theorem forced_shadow_extend {m : ℕ} {E F : Fin m → Fin m → Prop} {l j b : ℕ}
    (hb : Shared E F b)
    (hv : ∀ u v, query E [l,j] u v ↔ query F [l,j] u v) {u v : Fin m}
    (hpos : Walk E (l+b) u v) (hneg : ¬ Walk F (l+b) u v) :
    Walk F (j+b) u v := by
  obtain ⟨w, hw, hs⟩ := (walk_add_iff E l b u v).mp hpos
  have hsf := (hb w v).mp hs
  have hn : ¬ Walk F l u w := fun h => hneg ((walk_add_iff F l b u v).mpr ⟨w,h,hsf⟩)
  exact (walk_add_iff F j b u v).mpr ⟨w, forced_shadow hv hw hn, hsf⟩

#print axioms discrepancy_segment
#print axioms forced_shadow_extend
end OMA.S_path_query_determinacy_union_views
