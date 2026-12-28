import Triples
import FourSubsets
import OrderedLine
import LineGeometry
import IndexAP
open Finset GridTriples

namespace GridGeometry
noncomputable section
open scoped Classical

def countBad {m n : ℕ} (Q : Finset (Grid m n)) : ℕ :=
  ((Bad m n).filter (· ⊆ Q)).card

theorem bad_lines {m n : ℕ} {S : Finset (Grid m n)} (hS : S ∈ Bad m n) :
    Horizontal S ∨ Vertical S := by
  obtain ⟨hc,p,hp,q,hq,r,hr,h⟩ := mem_Bad_iff.mp hS
  have eqS (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : ({p,q,r} : Finset (Grid m n)) = S := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset,hp,hq,hr]
    · rw [hc]
      simp [hpq,hpr,hqr,card_insert_of_notMem]
  rcases h with ⟨hpq,hpr,hqr,h1,h2,_⟩|⟨hpq,hpr,hqr,h1,h2,_⟩
  · left; use p.2
    rw [← eqS hpq hpr hqr]
    simp [h1,h2]
  · right; use p.1
    rw [← eqS hpq hpr hqr]
    simp [h1,h2]

theorem countBad_gt_one_line {m n : ℕ} (Q : Finset (Grid m n))
    (hQ : Q.card = 4) (h : 1 < countBad Q) : Horizontal Q ∨ Vertical Q := by
  unfold countBad at h
  obtain ⟨s,hs,t,ht,hne⟩ := one_lt_card.mp h
  obtain ⟨hsB,hsQ⟩ := mem_filter.mp hs
  obtain ⟨htB,htQ⟩ := mem_filter.mp ht
  exact two_lines (mem_Bad_iff.mp hsB).1 (mem_Bad_iff.mp htB).1 hQ hsQ htQ hne
    (bad_lines hsB) (bad_lines htB)

def rowEmbed {m n : ℕ} (f : Fin 4 → Fin m) (hf : StrictMono f) (y : Fin n) :
    Fin 4 ↪ Grid m n :=
  ⟨fun i => (f i,y),fun _ _ h => hf.injective (congrArg Prod.fst h)⟩

theorem row_index {m n : ℕ} (f : Fin 4 → Fin m) (hf : StrictMono f) (y : Fin n) (i : Fin 4) :
    (∃ p ∈ (univ.map (rowEmbed f hf y)).erase (rowEmbed f hf y i),
     ∃ q ∈ (univ.map (rowEmbed f hf y)).erase (rowEmbed f hf y i),
     ∃ r ∈ (univ.map (rowEmbed f hf y)).erase (rowEmbed f hf y i),
       badTriple m n p q r) ↔ targetAP f i := by
  rw [← indexAP_iff f hf]
  have he (a b : Fin 4) : rowEmbed f hf y a ≠ rowEmbed f hf y b ↔ a ≠ b := by
    exact not_congr (rowEmbed f hf y).injective.eq_iff
  constructor
  · rintro ⟨p,hp,q,hq,r,hr,h⟩
    obtain ⟨hpne,hp⟩ := mem_erase.mp hp
    obtain ⟨hqne,hq⟩ := mem_erase.mp hq
    obtain ⟨hrne,hr⟩ := mem_erase.mp hr
    obtain ⟨a,_,rfl⟩ := mem_map.mp hp
    obtain ⟨b,_,rfl⟩ := mem_map.mp hq
    obtain ⟨c,_,rfl⟩ := mem_map.mp hr
    refine ⟨a,b,c,(he _ _).mp hpne,(he _ _).mp hqne,(he _ _).mp hrne,?_⟩
    rcases h with ⟨hab,hac,hbc,_,_,eq⟩|⟨hab,_,_,eq,_,_⟩
    · exact ⟨(he _ _).mp hab,(he _ _).mp hac,(he _ _).mp hbc,eq⟩
    · exact False.elim (hab (Prod.ext eq rfl))
  · rintro ⟨a,b,c,ha,hb,hc,hab,hac,hbc,eq⟩
    refine ⟨rowEmbed f hf y a,mem_erase.mpr ⟨(he _ _).mpr ha,mem_map.mpr ⟨a,mem_univ _,rfl⟩⟩,
      rowEmbed f hf y b,mem_erase.mpr ⟨(he _ _).mpr hb,mem_map.mpr ⟨b,mem_univ _,rfl⟩⟩,
      rowEmbed f hf y c,mem_erase.mpr ⟨(he _ _).mpr hc,mem_map.mpr ⟨c,mem_univ _,rfl⟩⟩,?_⟩
    exact Or.inl ⟨(he _ _).mpr hab,(he _ _).mpr hac,(he _ _).mpr hbc,rfl,rfl,eq⟩

theorem row_count {m n : ℕ} (f : Fin 4 → Fin m) (hf : StrictMono f) (y : Fin n) :
    countBad (univ.map (rowEmbed f hf y)) = countIndex f := by
  let e := rowEmbed f hf y
  let P : Finset (Grid m n) → Prop := fun S =>
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, badTriple m n p q r
  have hh : (Bad m n).filter (· ⊆ univ.map e) = ((univ.map e).powersetCard 3).filter P := by
    ext S
    simp only [mem_filter,mem_Bad_iff,mem_powersetCard,P]
    constructor
    · rintro ⟨⟨hc,hp⟩,hs⟩
      exact ⟨⟨hs,hc⟩,hp⟩
    · rintro ⟨⟨hs,hc⟩,hp⟩
      exact ⟨⟨hc,hp⟩,hs⟩
  unfold countBad countIndex
  change ((Bad m n).filter (· ⊆ univ.map e)).card = _
  rw [hh,count_erase_choices]
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,P,e]
  exact row_index f hf y i

theorem countBad_horizontal {m n : ℕ} (Q : Finset (Grid m n)) (hQ : Q.card = 4)
    (y : Fin n) (hy : ∀ p ∈ Q, p.2 = y) :
    ∃ f : Fin 4 → Fin m, ∃ hf : StrictMono f,
      Q = univ.map (rowEmbed f hf y) ∧ countBad Q = countIndex f := by
  obtain ⟨f,hf,he⟩ := horizontal_order Q hQ y hy
  refine ⟨f,hf,?_,?_⟩
  · rw [he,map_eq_image]
    rfl
  · have hh : Q = univ.map (rowEmbed f hf y) := by
      rw [he,map_eq_image]
      rfl
    rw [hh,row_count]

def swapGrid (m n : ℕ) : Grid m n ≃ Grid n m := Equiv.prodComm _ _

theorem swap_bad {m n : ℕ} (s : Finset (Grid m n)) :
    s ∈ Bad m n ↔ s.map (swapGrid m n).toEmbedding ∈ Bad n m := by
  let e := swapGrid m n
  have he (p q r : Grid m n) : badTriple m n p q r ↔ badTriple n m (e p) (e q) (e r) := by
    simp [badTriple,horizontal,vertical,e,swapGrid,or_comm]
  simp only [mem_Bad_iff,card_map]
  constructor
  · rintro ⟨hc,p,hp,q,hq,r,hr,h⟩
    exact ⟨hc,e p,mem_map_of_mem _ hp,e q,mem_map_of_mem _ hq,e r,mem_map_of_mem _ hr,(he p q r).mp h⟩
  · rintro ⟨hc,p,hp,q,hq,r,hr,h⟩
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hq
    obtain ⟨c,hc',rfl⟩ := mem_map.mp hr
    exact ⟨hc,a,ha,b,hb,c,hc',(he a b c).mpr h⟩

theorem swap_count {m n : ℕ} (Q : Finset (Grid m n)) :
    countBad (Q.map (swapGrid m n).toEmbedding) = countBad Q := by
  let e := swapGrid m n
  have eq : (Bad n m).filter (· ⊆ Q.map e.toEmbedding) =
      ((Bad m n).filter (· ⊆ Q)).map (e.finsetCongr.toEmbedding) := by
    ext S
    simp only [mem_filter,mem_map,Equiv.toEmbedding_apply,Equiv.finsetCongr_apply]
    constructor
    · rintro ⟨hB,hsub⟩
      let T := S.map e.symm.toEmbedding
      have hT : T.map e.toEmbedding = S := by
        simp [T,map_map]
      refine ⟨T,⟨?_,?_⟩,hT⟩
      · exact (swap_bad T).mpr (hT ▸ hB)
      · have hs : T.map e.toEmbedding ⊆ Q.map e.toEmbedding := hT ▸ hsub
        exact map_subset_map.mp hs
    · rintro ⟨T,⟨hB,hsub⟩,rfl⟩
      exact ⟨(swap_bad T).mp hB,map_subset_map.mpr hsub⟩
  unfold countBad
  change ((Bad n m).filter (· ⊆ Q.map e.toEmbedding)).card = _
  rw [eq,card_map]

theorem countBad_cap {m n : ℕ} (Q : Finset (Grid m n)) (hQ : Q.card = 4) :
    countBad Q ≤ 2 := by
  by_cases h : 1 < countBad Q
  · rcases countBad_gt_one_line Q hQ h with ⟨y,hy⟩|⟨x,hx⟩
    · obtain ⟨f,hf,_,hc⟩ := countBad_horizontal Q hQ y hy
      rw [hc]
      exact countIndex_le f hf
    · let e := swapGrid m n
      let S := Q.map e.toEmbedding
      have hs : S.card = 4 := by simp [S,hQ]
      have hy : ∀ p ∈ S, p.2 = x := by
        intro p hp
        obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
        exact hx q hq
      obtain ⟨f,hf,_,hc⟩ := countBad_horizontal S hs x hy
      have he : countBad S = countBad Q := swap_count Q
      rw [← he,hc]
      exact countIndex_le f hf
  · omega

#print axioms countBad_cap

end
end GridGeometry
