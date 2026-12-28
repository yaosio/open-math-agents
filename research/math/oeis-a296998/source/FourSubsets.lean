import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
open Finset
namespace GridGeometry

theorem erase_choices {α : Type*} [DecidableEq α] (e : Fin 4 ↪ α) :
    (univ.map e : Finset α).powersetCard 3 =
      (univ : Finset (Fin 4)).image (fun i => (univ.map e).erase (e i)) := by
  ext T
  simp only [mem_powersetCard, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hsub,hcard⟩
    have hc : (univ.map e : Finset α).card = 4 := by simp
    have hn : ¬ (univ.map e : Finset α) ⊆ T := by
      intro h
      have := card_le_card h
      omega
    obtain ⟨a, ha, hnot⟩ := not_subset.mp hn
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    use i
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      apply mem_erase.mpr
      exact ⟨fun he => hnot (he ▸ hx), hsub hx⟩
    · rw [card_erase_of_mem (mem_map.mpr ⟨i,mem_univ _,rfl⟩),hc,hcard]
  · rintro ⟨i,rfl⟩
    exact ⟨erase_subset _ _, by rw [card_erase_of_mem (mem_map.mpr ⟨i,mem_univ _,rfl⟩)]; simp⟩

theorem erase_injective {α : Type*} [DecidableEq α] (e : Fin 4 ↪ α) :
    Function.Injective (fun i => (univ.map e : Finset α).erase (e i)) := by
  intro i j h
  by_contra hne
  have hmem : e i ∈ (univ.map e : Finset α).erase (e j) :=
    mem_erase.mpr ⟨fun hh => hne (e.injective hh), mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  change (univ.map e).erase (e i) = (univ.map e).erase (e j) at h
  rw [← h] at hmem
  exact (notMem_erase _ _) hmem

theorem count_erase_choices {α : Type*} [DecidableEq α]
    (e : Fin 4 ↪ α) (P : Finset α → Prop) [DecidablePred P] :
    (((univ.map e : Finset α).powersetCard 3).filter P).card =
      ((univ : Finset (Fin 4)).filter (fun i => P ((univ.map e).erase (e i)))).card := by
  rw [erase_choices, filter_image, card_image_of_injective _ (erase_injective e)]

#print axioms count_erase_choices
end GridGeometry
