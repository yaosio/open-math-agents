import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

namespace OrthClique
open Finset SimpleGraph
variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
def Six (C : Finset (Fin n)) : Prop :=
  C.card = 6 ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y

lemma union_neighbors {C D : Finset (Fin n)} (c : Six G C) (d : Six G D)
    {v : Fin n} (hv : v ∈ C ∩ D) : (C ∪ D).erase v ⊆ G.neighborFinset v := by
  intro x hx
  obtain ⟨hxv,hx⟩ := mem_erase.mp hx
  obtain ⟨hvc,hvd⟩ := mem_inter.mp hv
  rw [mem_neighborFinset]
  rcases mem_union.mp hx with hc|hd
  · exact c.2 v hvc x hc hxv.symm
  · exact d.2 v hvd x hd hxv.symm

lemma union_bound (degree : G.maxDegree ≤ 6) {C D : Finset (Fin n)} (c : Six G C)
    (d : Six G D) (meet : (C ∩ D).Nonempty) :
    (C ∪ D).card ≤ 7 := by
  obtain ⟨v,hv⟩ := meet
  have h := card_le_card (union_neighbors G c d hv)
  rw [card_neighborFinset_eq_degree] at h
  have h2 := G.degree_le_maxDegree v
  have hv' := mem_union_left D (mem_inter.mp hv).1
  have h3 := card_erase_add_one hv'
  omega

lemma inter_bound (degree : G.maxDegree ≤ 6) {C D : Finset (Fin n)} (c : Six G C)
    (d : Six G D) (meet : (C ∩ D).Nonempty) :
    5 ≤ (C ∩ D).card := by
  have h := union_bound G degree c d meet
  have h2 := card_union_add_card_inter C D
  have hc := c.1
  have hd := d.1
  omega

lemma distinct_union (degree : G.maxDegree ≤ 6) {C D : Finset (Fin n)}
    (c : Six G C) (d : Six G D) (meet : (C ∩ D).Nonempty) (ne : C ≠ D) :
    (C ∪ D).card = 7 ∧ (C ∩ D).card = 5 := by
  have h := union_bound G degree c d meet
  have h2 := card_union_add_card_inter C D
  have hc := c.1
  have hd := d.1
  have hlt : 6 < (C ∪ D).card := by
    by_contra h'
    have hC : C = C ∪ D := eq_of_subset_of_card_le (subset_union_left) (by omega)
    have hD : D = C ∪ D := eq_of_subset_of_card_le (subset_union_right) (by omega)
    exact ne (hC.trans hD.symm)
  omega

lemma saturated (degree : G.maxDegree ≤ 6) {C D : Finset (Fin n)}
    (c : Six G C) (d : Six G D) (ne : C ≠ D) {v : Fin n} (hv : v ∈ C ∩ D) :
    G.neighborFinset v = (C ∪ D).erase v := by
  have h := distinct_union G degree c d ⟨v,hv⟩ ne
  have h2 := card_erase_add_one (mem_union_left D (mem_inter.mp hv).1)
  have h3 := G.degree_le_maxDegree v
  apply (eq_of_subset_of_card_le (union_neighbors G c d hv) _).symm
  rw [card_neighborFinset_eq_degree]
  omega

lemma meets_union_closed (degree : G.maxDegree ≤ 6) {C D E : Finset (Fin n)}
    (c : Six G C) (d : Six G D) (e : Six G E) (ne : C ≠ D)
    (meet : (C ∩ D).Nonempty) (me : (E ∩ (C ∪ D)).Nonempty) : E ⊆ C ∪ D := by
  obtain ⟨v,hv⟩ := me
  have he := (mem_inter.mp hv).1
  have hi : 5 ≤ (E ∩ C).card ∨ 5 ≤ (E ∩ D).card := by
    rcases mem_union.mp (mem_inter.mp hv).2 with hc|hd
    · exact Or.inl (inter_bound G degree e c ⟨v,mem_inter.mpr ⟨he,hc⟩⟩)
    · exact Or.inr (inter_bound G degree e d ⟨v,mem_inter.mpr ⟨he,hd⟩⟩)
  have count := (distinct_union G degree c d meet ne).2
  have common : (E ∩ (C ∩ D)).Nonempty := by
    have aux {A B : Finset (Fin n)} (hA : A.card = 6) (hB : B.card = 5)
        (hsub : B ⊆ A) (hE : 5 ≤ (E ∩ A).card) : (E ∩ B).Nonempty := by
      by_contra hnone
      have hdis : Disjoint (E ∩ A) B := by
        rw [Finset.disjoint_left]
        intro x hx hb
        exact hnone ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,hb⟩⟩
      have hcard := card_union_of_disjoint hdis
      have hs : (E ∩ A) ∪ B ⊆ A := union_subset inter_subset_right hsub
      have hh := card_le_card hs
      omega
    rcases hi with hc|hd
    · exact aux c.1 count inter_subset_left hc
    · exact aux d.1 count inter_subset_right hd
  obtain ⟨w,hw⟩ := common
  have hws := (mem_inter.mp hw).2
  have sat := saturated G degree c d ne hws
  intro x hx
  by_cases eq : x = w
  · exact eq.symm ▸ mem_union_left D (mem_inter.mp hws).1
  · have a := e.2 w (mem_inter.mp hw).1 x hx (Ne.symm eq)
    have am : x ∈ G.neighborFinset w := by simpa only [mem_neighborFinset] using a
    rw [sat] at am
    exact (mem_erase.mp am).2

/-- A block consists of a six-clique or two intersecting distinct six-cliques. -/
def Block (S : Finset (Fin n)) : Prop :=
  Six G S ∨ ∃ C D, Six G C ∧ Six G D ∧ C ≠ D ∧ (C ∩ D).Nonempty ∧ S = C ∪ D

def ClosedBlock (S : Finset (Fin n)) : Prop :=
  Block G S ∧ ∀ E, Six G E → (E ∩ S).Nonempty → E ⊆ S

lemma exists_closed (degree : G.maxDegree ≤ 6) {C : Finset (Fin n)} (hc : Six G C) :
    ∃ S, ClosedBlock G S ∧ C ⊆ S := by
  classical
  by_cases h : ∃ D, Six G D ∧ C ≠ D ∧ (C ∩ D).Nonempty
  · obtain ⟨D,hd,ne,me⟩ := h
    exact ⟨C ∪ D,⟨Or.inr ⟨C,D,hc,hd,ne,me,rfl⟩,
      fun E he m => meets_union_closed G degree hc hd he ne me m⟩,subset_union_left⟩
  · refine ⟨C,⟨Or.inl hc,?_⟩,Subset.rfl⟩
    intro E he me
    by_cases eq : C = E
    · exact eq.symm ▸ Subset.rfl
    · exact (h ⟨E,he,eq,by rwa [inter_comm]⟩).elim

lemma block_cover {S : Finset (Fin n)} (h : Block G S) {v : Fin n} (hv : v ∈ S) :
    ∃ C, Six G C ∧ v ∈ C ∧ C ⊆ S := by
  rcases h with h|⟨C,D,hc,hd,ne,m,rfl⟩
  · exact ⟨S,h,hv,Subset.rfl⟩
  · rcases mem_union.mp hv with a|b
    · exact ⟨C,hc,a,subset_union_left⟩
    · exact ⟨D,hd,b,subset_union_right⟩

lemma closed_disjoint_or_equal {S T : Finset (Fin n)} (hs : ClosedBlock G S)
    (ht : ClosedBlock G T) (me : (S ∩ T).Nonempty) : S = T := by
  have aux {S T : Finset (Fin n)} (hs : ClosedBlock G S)
      (ht : ClosedBlock G T) (me : (S ∩ T).Nonempty) : S ⊆ T := by
    obtain ⟨v,hv⟩ := me
    rcases hs.1 with hc|⟨C,D,hc,hd,ne,m,rfl⟩
    · exact ht.2 _ hc ⟨v,hv⟩
    · have hvt := (mem_inter.mp hv).2
      rcases mem_union.mp (mem_inter.mp hv).1 with hvc|hvd
      · have sc := ht.2 C hc ⟨v,mem_inter.mpr ⟨hvc,hvt⟩⟩
        obtain ⟨w,hw⟩ := m
        have sd := ht.2 D hd ⟨w,mem_inter.mpr ⟨(mem_inter.mp hw).2,sc (mem_inter.mp hw).1⟩⟩
        exact union_subset sc sd
      · have sd := ht.2 D hd ⟨v,mem_inter.mpr ⟨hvd,hvt⟩⟩
        obtain ⟨w,hw⟩ := m
        have sc := ht.2 C hc ⟨w,mem_inter.mpr ⟨(mem_inter.mp hw).1,sd (mem_inter.mp hw).2⟩⟩
        exact union_subset sc sd
  exact le_antisymm (aux hs ht me) (aux ht hs (by rwa [inter_comm]))

/-- The six-clique cover canonically partitions into closed blocks of size six
or seven; meeting blocks are equal. -/
theorem partition (degree : G.maxDegree ≤ 6)
    (cover : ∀ v, ∃ C, Six G C ∧ v ∈ C) :
    ∃ blk : Fin n → Finset (Fin n),
      (∀ v, ClosedBlock G (blk v) ∧ v ∈ blk v) ∧
      ∀ u v, u ∈ blk v ↔ blk u = blk v := by
  classical
  have h : ∀ v, ∃ S, ClosedBlock G S ∧ v ∈ S := by
    intro v
    obtain ⟨C,hC,hv⟩ := cover v
    obtain ⟨S,hS,hsub⟩ := exists_closed G degree hC
    exact ⟨S,hS,hsub hv⟩
  choose blk hblk using h
  refine ⟨blk,hblk,?_⟩
  intro u v
  exact ⟨fun hu => closed_disjoint_or_equal G (hblk u).1 (hblk v).1
    ⟨u,mem_inter.mpr ⟨(hblk u).2,hu⟩⟩,fun eq => eq ▸ (hblk u).2⟩

/-- A vertex in a closed clique block has at most one neighbor outside it. -/
theorem external_unique (degree : G.maxDegree ≤ 6)
    {S : Finset (Fin n)} (hS : Block G S) {v x y : Fin n}
    (hv : v ∈ S) (hx : x ∉ S) (hy : y ∉ S) (ex : G.Adj v x) (ey : G.Adj v y) :
    x = y := by
  obtain ⟨C,hc,vc,sub⟩ := block_cover G hS hv
  by_contra ne
  have hcx : x ∉ C.erase v := fun h => hx (sub (mem_erase.mp h).2)
  have hcy : y ∉ C.erase v := fun h => hy (sub (mem_erase.mp h).2)
  have hh : insert x (insert y (C.erase v)) ⊆ G.neighborFinset v := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · simpa only [mem_neighborFinset] using ex
    · rcases mem_insert.mp h with rfl|h
      · simpa only [mem_neighborFinset] using ey
      · rw [mem_neighborFinset]
        exact hc.2 v vc w (mem_erase.mp h).2 (mem_erase.mp h).1.symm
  have bound := card_le_card hh
  rw [card_neighborFinset_eq_degree, card_insert_of_notMem, card_insert_of_notMem hcy] at bound
  · have hc1 := hc.1
    have hc2 := card_erase_add_one vc
    have hd := G.degree_le_maxDegree v
    omega
  · simp [ne,hcx]

/-- A seven-vertex block has at most a single absent internal edge;
its two exceptional endpoints are the only possible external terminals. -/
theorem seven_structure (degree : G.maxDegree ≤ 6) {C D : Finset (Fin n)}
    (c : Six G C) (d : Six G D) (ne : C ≠ D) (me : (C ∩ D).Nonempty) :
    ∃ a b : Fin n, a ≠ b ∧ C \ D = {a} ∧ D \ C = {b} ∧
      (C ∪ D).card = 7 ∧
      (∀ x ∈ C ∪ D, ∀ y ∈ C ∪ D, x ≠ y →
        ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → G.Adj x y) ∧
      (∀ x ∈ C ∪ D, x ≠ a → x ≠ b → ∀ y, G.Adj x y → y ∈ C ∪ D) := by
  have counts := distinct_union G degree c d me ne
  have count := counts.2
  have hC := c.1
  have hD := d.1
  have left : (C \ D).card = 1 := by rw [card_sdiff,inter_comm D C,hC,count]
  have right : (D \ C).card = 1 := by rw [card_sdiff,hD,count]
  obtain ⟨a,ha⟩ := card_eq_one.mp left
  obtain ⟨b,hb⟩ := card_eq_one.mp right
  have am : a ∈ C \ D := by rw [ha]; simp
  have bm : b ∈ D \ C := by rw [hb]; simp
  refine ⟨a,b,fun eq => (mem_sdiff.mp am).2 (eq.symm ▸ (mem_sdiff.mp bm).1),ha,hb,counts.1,?_,?_⟩
  · intro x hx y hy xy exc
    by_cases xc : x ∈ C
    · by_cases yc : y ∈ C
      · exact c.2 x xc y yc xy
      · have yd := (mem_union.mp hy).resolve_left yc
        by_cases xd : x ∈ D
        · exact d.2 x xd y yd xy
        · have xa : x = a := by have := mem_sdiff.mpr ⟨xc,xd⟩; rwa [ha,mem_singleton] at this
          have yb : y = b := by have := mem_sdiff.mpr ⟨yd,yc⟩; rwa [hb,mem_singleton] at this
          exact (exc (Or.inl ⟨xa,yb⟩)).elim
    · have xd := (mem_union.mp hx).resolve_left xc
      by_cases yd : y ∈ D
      · exact d.2 x xd y yd xy
      · have yc := (mem_union.mp hy).resolve_right yd
        have xb : x = b := by have := mem_sdiff.mpr ⟨xd,xc⟩; rwa [hb,mem_singleton] at this
        have ya : y = a := by have := mem_sdiff.mpr ⟨yc,yd⟩; rwa [ha,mem_singleton] at this
        exact (exc (Or.inr ⟨xb,ya⟩)).elim
  · intro x hx xa xb y adj
    have xc : x ∈ C := by
      by_contra h
      have hm := mem_sdiff.mpr ⟨(mem_union.mp hx).resolve_left h,h⟩
      rw [hb,mem_singleton] at hm
      exact xb hm
    have xd : x ∈ D := by
      by_contra h
      have hm := mem_sdiff.mpr ⟨xc,h⟩
      rw [ha,mem_singleton] at hm
      exact xa hm
    have sat := saturated G degree c d ne (mem_inter.mpr ⟨xc,xd⟩)
    have hm : y ∈ G.neighborFinset x := by simpa only [mem_neighborFinset] using adj
    rw [sat] at hm
    exact (mem_erase.mp hm).2

#print axioms external_unique
#print axioms seven_structure
#print axioms partition
end OrthClique
