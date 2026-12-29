import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace RegularFactors
open Finset
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
variable (src tgt : E → V)

lemma count_fibers (U : Finset E) (g : E → V) (S : Finset V) (k : Nat)
    (h : ∀ v, (U.filter (fun e => g e = v)).card = k) :
    (U.filter (fun e => g e ∈ S)).card = S.card*k := by
  have eq : U.filter (fun e => g e ∈ S) =
      S.biUnion (fun v => U.filter (fun e => g e = v)) := by
    ext e
    simp only [mem_filter,mem_biUnion]
    constructor
    · rintro ⟨he,hs⟩
      exact ⟨g e,hs,he,rfl⟩
    · rintro ⟨v,hv,he,rfl⟩
      exact ⟨he,hv⟩
  rw [eq,card_biUnion]
  · simp [h]
  · intro a ha b hb ne
    change Disjoint (U.filter (fun e => g e = a)) (U.filter (fun e => g e = b))
    rw [Finset.disjoint_left]
    intro e ea eb
    exact ne ((mem_filter.mp ea).2.symm.trans (mem_filter.mp eb).2)

/-- A positive regular directed multigraph admits a set of edges
with one entering and one leaving every vertex (loops are allowed). -/
theorem one_factor (U : Finset E) (k : Nat) (hk : 0 < k)
    (hs : ∀ v, (U.filter (fun e => src e = v)).card = k)
    (ht : ∀ v, (U.filter (fun e => tgt e = v)).card = k) :
    ∃ M : Finset E, M ⊆ U ∧
      (∀ v, (M.filter (fun e => src e = v)).card = 1) ∧
      ∀ v, (M.filter (fun e => tgt e = v)).card = 1 := by
  classical
  let T := fun v => (U.filter (fun e => src e = v)).image tgt
  have hall (S : Finset V) : S.card ≤ (S.biUnion T).card := by
    have incl : U.filter (fun e => src e ∈ S) ⊆ U.filter (fun e => tgt e ∈ S.biUnion T) := by
      intro e h
      obtain ⟨hU,hS⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hU,mem_biUnion.mpr ⟨src e,hS,mem_image.mpr ⟨e,mem_filter.mpr ⟨hU,rfl⟩,rfl⟩⟩⟩
    have le := card_le_card incl
    rw [count_fibers U src S k hs,count_fibers U tgt (S.biUnion T) k ht] at le
    exact Nat.le_of_mul_le_mul_right le hk
  obtain ⟨f,fi,fh⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  have fs : Function.Surjective f := Finite.surjective_of_injective fi
  have choice : ∀ v, ∃ e ∈ U, src e = v ∧ tgt e = f v := by
    intro v
    obtain ⟨e,he,hf⟩ := mem_image.mp (fh v)
    exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2,hf⟩
  choose e eu es et using choice
  let M := univ.image e
  have inc : M ⊆ U := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact eu v
  refine ⟨M,inc,?_,?_⟩
  · intro v
    have eq : M.filter (fun x => src x = v) = {e v} := by
      ext x
      simp only [M,mem_filter,mem_image,mem_univ,true_and,mem_singleton]
      constructor
      · rintro ⟨⟨w,rfl⟩,h⟩
        rw [es w] at h
        subst w
        rfl
      · rintro rfl
        exact ⟨⟨v,rfl⟩,es v⟩
    simp [eq]
  · intro v
    obtain ⟨w,hw⟩ := fs v
    have eq : M.filter (fun x => tgt x = v) = {e w} := by
      ext x
      simp only [M,mem_filter,mem_image,mem_univ,true_and,mem_singleton]
      constructor
      · rintro ⟨⟨a,rfl⟩,h⟩
        have eq := fi ((et a).symm.trans (h.trans hw.symm))
        subst a
        rfl
      · rintro rfl
        exact ⟨⟨w,rfl⟩,(et w).trans hw⟩
    simp [eq]

lemma remove_count (U M : Finset E) (g : E → V) (k : Nat)
    (inc : M ⊆ U) (hu : ∀ v, (U.filter (fun e => g e = v)).card = k+1)
    (hm : ∀ v, (M.filter (fun e => g e = v)).card = 1) :
    ∀ v, ((U \ M).filter (fun e => g e = v)).card = k := by
  intro v
  have eq : (U \ M).filter (fun e => g e = v) =
      U.filter (fun e => g e = v) \ M.filter (fun e => g e = v) := by
    ext e
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [eq,card_sdiff_of_subset]
  · rw [hu,hm]
    omega
  · exact filter_subset_filter _ inc

/-- A k-regular directed multigraph can be split into k permutation factors.
The color of every edge is below k, and distinct edges at a common source
or common target get distinct colors. -/
theorem color (U : Finset E) (k : Nat)
    (hs : ∀ v, (U.filter (fun e => src e = v)).card = k)
    (ht : ∀ v, (U.filter (fun e => tgt e = v)).card = k) :
    ∃ c : E → Nat, (∀ e ∈ U, c e < k) ∧
      ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (src a = src b ∨ tgt a = tgt b) → c a ≠ c b := by
  classical
  induction k generalizing U with
  | zero =>
    have empty : U = ∅ := by
      by_contra ne
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ne
      have h : 0 < (U.filter (fun e => src e = src x)).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
      rw [hs (src x)] at h
      omega
    subst U
    exact ⟨fun _ => 0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨M,inc,ms,mt⟩ := one_factor src tgt U (k+1) (by omega) hs ht
    obtain ⟨c,hc,hsep⟩ := ih (U \ M) (remove_count U M src k inc hs ms)
      (remove_count U M tgt k inc ht mt)
    let d := fun e => if e ∈ M then k else c e
    refine ⟨d,?_,?_⟩
    · intro x hx
      by_cases h : x ∈ M
      · simp [d,h]
      · simp [d,h]
        exact (hc x (mem_sdiff.mpr ⟨hx,h⟩)).le
    · intro a ha b hb ne e
      have one : ∀ (g : E → V), (∀ v, (M.filter (fun e => g e = v)).card = 1) →
          a ∈ M → b ∈ M → g a = g b → False := by
        intro g hg am bm eq
        have sub : ({a,b} : Finset E) ⊆ M.filter (fun e => g e = g a) := by
          intro x hx
          rcases mem_insert.mp hx with rfl|h
          · exact mem_filter.mpr ⟨am,rfl⟩
          · rw [mem_singleton] at h
            subst x
            exact mem_filter.mpr ⟨bm,eq.symm⟩
        have ctr := card_le_card sub
        rw [hg,card_insert_of_notMem (by simpa using ne),card_singleton] at ctr
        omega
      by_cases am : a ∈ M <;> by_cases bm : b ∈ M
      · exact False.elim (e.elim (one src ms am bm) (one tgt mt am bm))
      · simp [d,am,bm]
        exact (hc b (mem_sdiff.mpr ⟨hb,bm⟩)).ne.symm
      · simp [d,am,bm]
        exact (hc a (mem_sdiff.mpr ⟨ha,am⟩)).ne
      · simpa [d,am,bm] using hsep a (mem_sdiff.mpr ⟨ha,am⟩) b (mem_sdiff.mpr ⟨hb,bm⟩) ne e

#print axioms color
end RegularFactors
