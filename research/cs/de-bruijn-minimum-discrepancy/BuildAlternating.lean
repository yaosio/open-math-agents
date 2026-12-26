import PairedRows
namespace BuildAlternating
open LatinProlong PathDouble CycleSplice PairedRows

structure CyclicOrder (A : Type) where
  next : A→A
  prev : A→A
  left : ∀ a, prev (next a)=a
  right : ∀ a, next (prev a)=a
  row : A→List A
  head : ∀ a, (row a).head?=some a
  last : ∀ a, (row a).getLast?=some (prev a)
  nodup : ∀ a, (row a).Nodup
  full : ∀ a b, b∈row a
  arcs : ∀ s a b, (a,b)∈chain (row s) ↔ a≠prev s ∧ b=next a

noncomputable def inverse {A B : Type} (f : A→B) (hf : Bij f) (b : B) : A :=
  Classical.choose (hf.2 b)

theorem inverse_right {A B : Type} (f : A→B) (hf : Bij f) (b : B) :
    f (inverse f hf b)=b := Classical.choose_spec (hf.2 b)

theorem inverse_left {A B : Type} (f : A→B) (hf : Bij f) (a : A) :
    inverse f hf (f a)=a := hf.1 (inverse_right f hf (f a))

variable {A : Type} (O : CyclicOrder A) (L : A→A→A) (hL : Latin L)
    (t : A→A) (ht : Bij t) (hc : Bij (fun a=>L a (t a)))

noncomputable def g (s a : A) : A :=
  inverse t ht (inverse (L (O.prev a)) (hL.1 (O.prev a)) (L s (t s)))

theorem g_iff (s a b : A) :
    g O L hL t ht s a=b ↔ L (O.prev a) (t b)=L s (t s) := by
  unfold g
  constructor
  · intro h
    rw [←h,inverse_right t ht, inverse_right (L (O.prev a)) (hL.1 (O.prev a))]
  · intro h
    apply ht.1
    rw [inverse_right t ht]
    apply (hL.1 _).1
    rw [inverse_right (L (O.prev a)) (hL.1 (O.prev a)),h]

theorem g_bij (s : A) : Bij (g O L hL t ht s) := by
  refine ⟨?_,?_⟩
  · intro a b h
    have h1 := (g_iff O L hL t ht s a (g O L hL t ht s a)).1 rfl
    have h2 := (g_iff O L hL t ht s b (g O L hL t ht s a)).1 h.symm
    have H := (hL.2 _).1 (h1.trans h2.symm)
    rw [← O.right a,← O.right b,H]
  · intro b
    obtain ⟨a,ha⟩ := (hL.2 (t b)).2 (L s (t s))
    exact ⟨O.next a,(g_iff O L hL t ht s (O.next a) b).2 (by rw [O.left]; exact ha)⟩

theorem g_next_self (s : A) : g O L hL t ht s (O.next s)=s := by
  exact (g_iff O L hL t ht s (O.next s) s).2 (by rw [O.left])

noncomputable def altRow (s : A) : List (Sum A A) :=
  paired (g O L hL t ht s) (O.row (O.next s))

theorem alt_head (s:A) : (altRow O L hL t ht s).head?=some (.inr s) := by
  unfold altRow
  have h := O.head (O.next s)
  generalize he : O.row (O.next s)=l at h ⊢
  cases l with
  | nil => simp at h
  | cons a l =>
    simp only [List.head?_cons,Option.some.injEq] at h
    subst a
    rw [paired_head,g_next_self]

theorem alt_last (s:A) : (altRow O L hL t ht s).getLast?=some (.inl s) := by
  unfold altRow
  rw [paired_last,O.last,O.left]
  rfl

theorem alt_BA (s a b:A) :
    (Sum.inr b,Sum.inl a) ∈ chain (altRow O L hL t ht s) ↔ L (O.prev a) (t b)=L s (t s) := by
  unfold altRow
  rw [arcBA]
  simp [O.full,g_iff O L hL t ht]

theorem alt_AB (s a b:A) :
    (Sum.inl a,Sum.inr b) ∈ chain (altRow O L hL t ht s) ↔ a≠s ∧ L a (t b)=L s (t s) := by
  unfold altRow
  rw [arcAB]
  constructor
  · intro ⟨c,h,j⟩
    obtain ⟨h1,h2⟩ := (O.arcs (O.next s) a c).1 h
    rw [O.left] at h1
    subst c
    have H := (g_iff O L hL t ht s (O.next a) b).1 j
    rw [O.left] at H
    exact ⟨h1,H⟩
  · intro ⟨h1,h2⟩
    refine ⟨O.next a,(O.arcs (O.next s) a (O.next a)).2 ⟨?_,rfl⟩,?_⟩
    · simpa [O.left] using h1
    · exact (g_iff O L hL t ht s (O.next a) b).2 (by rw [O.left,h2])

include hc in
theorem ba_cover (a b:A) : Unique (fun s => (Sum.inr a,Sum.inl b) ∈ chain (altRow O L hL t ht s)) := by
  obtain ⟨s,hs⟩ := hc.2 (L (O.prev b) (t a))
  refine ⟨s,(alt_BA O L hL t ht s b a).2 hs.symm,?_⟩
  intro x hx
  exact hc.1 (((alt_BA O L hL t ht x b a).1 hx).symm.trans hs.symm)

include hc in
theorem ab_cover (a b:A) (hne:a≠b) : Unique (fun s => (Sum.inl a,Sum.inr b) ∈ chain (altRow O L hL t ht s)) := by
  obtain ⟨s,hs⟩ := hc.2 (L a (t b))
  have hne' : a≠s := by
    intro H
    subst s
    exact hne (ht.1 ((hL.1 a).1 hs))
  refine ⟨s,(alt_AB O L hL t ht s a b).2 ⟨hne',hs.symm⟩,?_⟩
  intro x hx
  exact hc.1 (((alt_AB O L hL t ht x a b).1 hx).2.symm.trans hs.symm)

include hc in
theorem no_match (a s:A) : (Sum.inl a,Sum.inr a) ∉ chain (altRow O L hL t ht s) := by
  intro h
  obtain ⟨h1,h2⟩ := (alt_AB O L hL t ht s a a).1 h
  exact h1 (hc.1 h2)

noncomputable def build : AlternatingRows A where
  row := altRow O L hL t ht
  start_eq := alt_head O L hL t ht
  finish_eq := alt_last O L hL t ht
  nodup := fun s=>PairedRows.nodup _ (g_bij O L hL t ht s).1 _ (O.nodup _)
  full := fun s=>PairedRows.full _ (g_bij O L hL t ht s).2 _ (O.full _)
  noAA := fun a b _s=>PairedRows.noAA _ a b _
  noBB := fun a b _s=>PairedRows.noBB _ a b _
  noMatch := no_match O L hL t ht hc
  coverAB := ab_cover O L hL t ht hc
  coverBA := ba_cover O L hL t ht hc

end BuildAlternating

#print axioms BuildAlternating.build
