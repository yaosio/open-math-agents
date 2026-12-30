-- General forced equality in a tight finite coloring. No geometry needed.
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace TightColoring

/-- If two full rainbow sets differ in just one element, the exchanged
elements have equal colors. -/
theorem rainbow_swap {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
    (c : α → β) (S : Finset α) {u v : α}
    (hu : u∉S) (hv : v∉S)
    (hcard : S.card+1=Fintype.card β)
    (hU : Set.InjOn c (↑(insert u S) : Set α))
    (hV : Set.InjOn c (↑(insert v S) : Set α)) :
    c u=c v := by
  have hVcard : ((insert v S).image c).card=Fintype.card β := by
    rw [Finset.card_image_of_injOn hV,Finset.card_insert_of_notMem hv,hcard]
  have hfull : (insert v S).image c=Finset.univ :=
    (Finset.card_eq_iff_eq_univ _).1 hVcard
  have hmem : c u∈(insert v S).image c := by rw [hfull]; exact Finset.mem_univ _
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hmem
  rcases Finset.mem_insert.mp hw with rfl|hw
  · exact he.symm
  · have huw : u=w := hU (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hw) he.symm
    exact False.elim (hu (huw ▸ hw))

end TightColoring
#print axioms TightColoring.rainbow_swap
