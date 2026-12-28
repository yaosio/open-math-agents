import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

open Finset
namespace GridGeometry

abbrev Point (m n : ℕ) := Fin m × Fin n
def Horizontal {m n : ℕ} (s : Finset (Point m n)) : Prop :=
  ∃ y : Fin n, ∀ p ∈ s, p.2 = y
def Vertical {m n : ℕ} (s : Finset (Point m n)) : Prop :=
  ∃ x : Fin m, ∀ p ∈ s, p.1 = x

theorem mixed_small {m n : ℕ} {s t : Finset (Point m n)}
    (hs : Horizontal s) (ht : Vertical t) : (s ∩ t).card ≤ 1 := by
  obtain ⟨y,hy⟩ := hs
  obtain ⟨x,hx⟩ := ht
  rw [Finset.card_le_one]
  intro a ha b hb
  apply Prod.ext
  · exact (hx a (mem_inter.mp ha).2).trans (hx b (mem_inter.mp hb).2).symm
  · exact (hy a (mem_inter.mp ha).1).trans (hy b (mem_inter.mp hb).1).symm

theorem intersection_two {α : Type*} [DecidableEq α] {s t q : Finset α}
    (hs : s.card = 3) (ht : t.card = 3) (hq : q.card = 4)
    (hsub : s ⊆ q) (htsub : t ⊆ q) : 2 ≤ (s ∩ t).card := by
  have h := card_union_add_card_inter s t
  have h2 := card_le_card (union_subset hsub htsub)
  omega

theorem union_eq {α : Type*} [DecidableEq α] {s t q : Finset α}
    (hs : s.card = 3) (ht : t.card = 3) (hq : q.card = 4)
    (hsub : s ⊆ q) (htsub : t ⊆ q) (hne : s ≠ t) : s ∪ t = q := by
  have h : s ∪ t ⊆ q := union_subset hsub htsub
  apply eq_of_subset_of_card_le h
  by_contra hlt
  have hle : (s ∪ t).card ≤ 3 := by omega
  have eqs : s = s ∪ t := eq_of_subset_of_card_le subset_union_left (by omega)
  have eqt : t = s ∪ t := eq_of_subset_of_card_le subset_union_right (by omega)
  exact hne (eqs.trans eqt.symm)

theorem two_lines {m n : ℕ} {s t q : Finset (Point m n)}
    (hs : s.card = 3) (ht : t.card = 3) (hq : q.card = 4)
    (hsub : s ⊆ q) (htsub : t ⊆ q) (hne : s ≠ t)
    (h1 : Horizontal s ∨ Vertical s) (h2 : Horizontal t ∨ Vertical t) :
    Horizontal q ∨ Vertical q := by
  have hi := intersection_two hs ht hq hsub htsub
  have hu := union_eq hs ht hq hsub htsub hne
  rcases h1 with ⟨y,hy⟩ | ⟨x,hx⟩
  · rcases h2 with ⟨z,hz⟩ | hv
    · have hn : (s ∩ t).Nonempty := card_pos.mp (by omega)
      obtain ⟨p,hp⟩ := hn
      have he := (hy p (mem_inter.mp hp).1).symm.trans (hz p (mem_inter.mp hp).2)
      subst z
      left; use y
      intro p hp
      rw [← hu,mem_union] at hp
      exact hp.elim (hy p) (hz p)
    · have := mixed_small ⟨y,hy⟩ hv
      omega
  · rcases h2 with hh | ⟨z,hz⟩
    · have h := mixed_small hh ⟨x,hx⟩
      rw [inter_comm] at h
      omega
    · have hn : (s ∩ t).Nonempty := card_pos.mp (by omega)
      obtain ⟨p,hp⟩ := hn
      have he := (hx p (mem_inter.mp hp).1).symm.trans (hz p (mem_inter.mp hp).2)
      subst z
      right; use x
      intro p hp
      rw [← hu,mem_union] at hp
      exact hp.elim (hx p) (hz p)

#print axioms two_lines
end GridGeometry
