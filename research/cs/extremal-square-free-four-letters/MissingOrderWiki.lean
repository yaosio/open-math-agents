import Lean
/-! Structural restrictions on extremal square-free words over an arbitrary alphabet.
    Each missing distinct bigram respects occurrence order, and all such pairs form a partial order. -/
namespace SadieSquareFree
theorem ins_get {α : Type} (w : List α) (b : Nat) (c : α) (hb : b ≤ w.length) (j : Nat) :
    (w.take b ++ c :: w.drop b)[j]? =
      if j < b then w[j]? else if j = b then some c else w[j - 1]? := by
  have hl : (w.take b).length = b := by simp [hb]
  by_cases h1 : j < b
  · rw [List.getElem?_append_left (by omega), List.getElem?_take, if_pos h1, if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : j = b
    · subst j
      rw [List.getElem?_append_right (by omega), hl]
      simp
    · rw [if_neg h2, List.getElem?_append_right (by omega), hl]
      obtain ⟨k, rfl⟩ : ∃ k, j = b + k + 1 := ⟨j - b - 1, by omega⟩
      rw [show b + k + 1 - b = k + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop]
      congr 1

def SFIdx {α : Type} (w : List α) : Prop :=
  ∀ i l : Nat, 1 ≤ l → i + 2*l ≤ w.length →
    ¬ ∀ j : Nat, i ≤ j → j < i+l → w[j]? = w[j+l]?

def NoPair {α : Type} (w : List α) (a b : α) : Prop :=
  ∀ j : Nat, j+1 < w.length → ¬ (w[j]? = some a ∧ w[j+1]? = some b)

def ins {α : Type} (w : List α) (b : Nat) (c : α) : List α :=
  w.take b ++ c :: w.drop b

theorem sf_take {α : Type} (w : List α) (h : SFIdx w) (b : Nat) : SFIdx (w.take b) := by
  intro i l hl hi hs
  have hb : (w.take b).length ≤ w.length := by simp; omega
  have hb' : (w.take b).length ≤ b := by simp; omega
  apply h i l hl (by omega)
  intro j hj hj'
  have he := hs j hj hj'
  simpa only [List.getElem?_take, if_pos (show j < b by omega),
    if_pos (show j+l < b by omega)] using he

theorem append_fresh {α : Type} (w : List α) (h : SFIdx w) (c : α)
    (hc : ∀ j, j < w.length → w[j]? ≠ some c) : SFIdx (w ++ [c]) := by
  intro i l hl hi hs
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hle : i+2*l ≤ w.length
  · apply h i l hl hle
    intro j hj hj'
    have he := hs j hj hj'
    rwa [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)] at he
  · have he := hs (w.length-l) (by omega) (by omega)
    rw [show w.length-l+l = w.length by omega,
      List.getElem?_append_left (by omega),
      List.getElem?_append_right (by omega)] at he
    have he' : w[w.length-l]? = some c := by simpa using he
    exact hc (w.length-l) (by omega) he'

theorem ins_prefix_get {α : Type} (w : List α) (b j : Nat) (c : α)
    (hb : b ≤ w.length) (hj : j ≤ b) :
    (w.take b ++ [c])[j]? = (ins w b c)[j]? := by
  have hl : (w.take b).length = b := by simp [hb]
  unfold ins
  rw [ins_get w b c hb]
  by_cases hlt : j < b
  · rw [List.getElem?_append_left (by omega), List.getElem?_take, if_pos hlt, if_pos hlt]
  · have he : j = b := by omega
    subst j
    rw [List.getElem?_append_right (by omega), hl]
    simp

/-- If the new right bigram is absent, a nontrivial square must end at the insertion. -/
theorem safe_insert_missing_right {α : Type} (w : List α) (h : SFIdx w)
    (b : Nat) (c x : α) (hb : b < w.length) (hx : w[b]? = some x)
    (hcx : c ≠ x) (hm : NoPair w c x)
    (hp : SFIdx (w.take b ++ [c])) : SFIdx (ins w b c) := by
  have hb' : b ≤ w.length := by omega
  have hlen : (ins w b c).length = w.length+1 := by
    simp [ins, hb']; omega
  intro i l hl hi hs
  rw [hlen] at hi
  have eqget (j : Nat) := ins_get w b c hb' j
  by_cases hleft : b < i
  · apply h (i-1) l hl (by omega)
    intro j hj hj'
    have he := hs (j+1) (by omega) (by omega)
    change (w.take b ++ c :: w.drop b)[j+1]? =
      (w.take b ++ c :: w.drop b)[j+1+l]? at he
    rw [eqget, eqget, if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)] at he
    simpa only [show j+1-1 = j by omega, show j+1+l-1 = j+l by omega] using he
  by_cases hright : i+2*l ≤ b
  · apply h i l hl (by omega)
    intro j hj hj'
    have he := hs j hj hj'
    change (w.take b ++ c :: w.drop b)[j]? =
      (w.take b ++ c :: w.drop b)[j+l]? at he
    rwa [eqget, eqget, if_pos (by omega), if_pos (by omega)] at he
  by_cases hend : i+2*l = b+1
  · have hlenp : (w.take b ++ [c]).length = b+1 := by simp [hb']
    apply hp i l hl (by omega)
    intro j hj hj'
    rw [ins_prefix_get w b j c hb' (by omega),
      ins_prefix_get w b (j+l) c hb' (by omega)]
    exact hs j hj hj'
  have hcget : (ins w b c)[b]? = some c := by
    unfold ins
    rw [eqget, if_neg (by omega), if_pos rfl]
  have hxget : (ins w b c)[b+1]? = some x := by
    unfold ins
    rw [eqget, if_neg (by omega), if_neg (by omega)]
    simpa using hx
  by_cases hmid : b+1 = i+l
  · by_cases hl1 : l = 1
    · have he := hs b (by omega) (by omega)
      rw [hl1, hcget, hxget] at he
      exact hcx (Option.some.inj he)
    · apply h i (l-1) (by omega) (by omega)
      intro j hj hj'
      have he := hs j hj (by omega)
      change (w.take b ++ c :: w.drop b)[j]? =
        (w.take b ++ c :: w.drop b)[j+l]? at he
      rw [eqget, eqget, if_pos (by omega), if_neg (by omega), if_neg (by omega)] at he
      simpa only [show j+l-1 = j+(l-1) by omega] using he
  by_cases hfirst : b+1 < i+l
  · have h1 := hs b (by omega) (by omega)
    have h2 := hs (b+1) (by omega) hfirst
    rw [hcget] at h1
    rw [hxget] at h2
    change some c = (w.take b ++ c :: w.drop b)[b+l]? at h1
    change some x = (w.take b ++ c :: w.drop b)[b+1+l]? at h2
    rw [eqget, if_neg (by omega), if_neg (by omega)] at h1
    rw [eqget, if_neg (by omega), if_neg (by omega)] at h2
    apply hm (b+l-1) (by omega)
    exact ⟨h1.symm, by simpa only [show b+1+l-1 = b+l-1+1 by omega] using h2.symm⟩
  · have hsecond : i+l ≤ b := by omega
    have h1 := hs (b-l) (by omega) (by omega)
    have h2 := hs (b-l+1) (by omega) (by omega)
    rw [show b-l+l = b by omega, hcget] at h1
    rw [show b-l+1+l = b+1 by omega, hxget] at h2
    change (w.take b ++ c :: w.drop b)[b-l]? = some c at h1
    change (w.take b ++ c :: w.drop b)[b-l+1]? = some x at h2
    rw [eqget, if_pos (by omega)] at h1
    rw [eqget, if_pos (by omega)] at h2
    exact hm (b-l) (by omega) ⟨h1,h2⟩

/-- Missing ordered pairs in an extremal word respect first-occurrence order. -/
theorem missing_first {α : Type} (w : List α) (h : SFIdx w)
    (hex : ∀ b c, b ≤ w.length → ¬ SFIdx (ins w b c))
    (a b : α) (hab : a ≠ b) (hm : NoPair w a b)
    (j : Nat) (hj : j < w.length) (hx : w[j]? = some b) :
    ∃ i, i < j ∧ w[i]? = some a := by
  apply Classical.byContradiction
  intro hn
  have hpre := sf_take w h j
  have hlen : (w.take j).length = j := by simp [Nat.le_of_lt hj]
  have hf : ∀ i, i < (w.take j).length → (w.take j)[i]? ≠ some a := by
    intro i hi hia
    rw [hlen] at hi
    rw [List.getElem?_take, if_pos hi] at hia
    exact hn ⟨i,hi,hia⟩
  exact hex j a (by omega)
    (safe_insert_missing_right w h j a b hj hx hab hm (append_fresh (w.take j) hpre a hf))

/-- Appending a letter that makes a missing, nonrepeating final bigram is safe. -/
theorem append_missing_left {α : Type} (w : List α) (h : SFIdx w) (c x : α)
    (hn : 0 < w.length) (hx : w[w.length-1]? = some x)
    (hxc : x ≠ c) (hm : NoPair w x c) : SFIdx (w ++ [c]) := by
  intro i l hl hi hs
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hle : i+2*l ≤ w.length
  · apply h i l hl hle
    intro j hj hj'
    have he := hs j hj hj'
    rwa [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)] at he
  have he := hs (w.length-l) (by omega) (by omega)
  rw [show w.length-l+l = w.length by omega,
    List.getElem?_append_left (by omega),
    List.getElem?_append_right (by omega)] at he
  have he' : w[w.length-l]? = some c := by simpa using he
  by_cases h1 : l=1
  · rw [h1, hx] at he'
    exact hxc (Option.some.inj he')
  have he2 := hs (w.length-l-1) (by omega) (by omega)
  rw [show w.length-l-1+l = w.length-1 by omega,
    List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),hx] at he2
  exact hm (w.length-l-1) (by omega)
    ⟨he2,by simpa only [show w.length-l-1+1=w.length-l by omega] using he'⟩

theorem noPair_take {α : Type} (w : List α) (a b : α) (m : Nat)
    (h : NoPair w a b) : NoPair (w.take m) a b := by
  intro j hj hh
  have hlen1 : (w.take m).length ≤ w.length := by simp; omega
  have hlen2 : (w.take m).length ≤ m := by simp; omega
  apply h j (by omega)
  have ha := hh.1
  have hb := hh.2
  rw [List.getElem?_take, if_pos (show j<m by omega)] at ha
  rw [List.getElem?_take, if_pos (show j+1<m by omega)] at hb
  exact ⟨ha,hb⟩

/-- Transitivity of distinct missing bigrams in an extremal square-free word. -/
theorem missing_trans {α : Type} (w : List α) (h : SFIdx w)
    (hex : ∀ b c, b ≤ w.length → ¬ SFIdx (ins w b c))
    (a c b : α) (hac : a ≠ c) (hcb : c ≠ b)
    (hm1 : NoPair w a c) (hm2 : NoPair w c b) : NoPair w a b := by
  intro j hj hh
  let U := w.take (j+1)
  have hlen : U.length = j+1 := by simp [U]; omega
  have hlast : U[U.length-1]? = some a := by
    rw [hlen,show j+1-1=j by omega]
    simp only [U,List.getElem?_take,if_pos (show j<j+1 by omega)]
    exact hh.1
  have hp := append_missing_left U (sf_take w h (j+1)) c a (by omega)
    hlast hac (noPair_take w a c (j+1) hm1)
  exact hex (j+1) c (by omega)
    (safe_insert_missing_right w h (j+1) c b hj hh.2 hcb hm2 hp)

/-- In an extremal word, two symbols occurring in the word cannot be mutually missing. -/
theorem missing_antisym {α : Type} (w : List α) (h : SFIdx w)
    (hex : ∀ b c, b ≤ w.length → ¬ SFIdx (ins w b c))
    (a b : α) (hab : a ≠ b) (hm1 : NoPair w a b) (hm2 : NoPair w b a)
    (ja : Nat) (hja : ja < w.length) (ha : w[ja]? = some a) : False := by
  have noneBoth : ∀ j, j < w.length → w[j]? ≠ some a ∧ w[j]? ≠ some b := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      constructor
      · intro ha'
        obtain ⟨i,hi,hb'⟩ := missing_first w h hex b a (fun e => hab e.symm) hm2 j hj ha'
        exact (ih i hi (by omega)).2 hb'
      · intro hb'
        obtain ⟨i,hi,ha'⟩ := missing_first w h hex a b hab hm1 j hj hb'
        exact (ih i hi (by omega)).1 ha'
  exact (noneBoth ja hja).1 ha


theorem sf_reverse {α : Type} (w : List α) (h : SFIdx w) : SFIdx w.reverse := by
  intro i l hl hi hs
  rw [List.length_reverse] at hi
  let a := w.length-i-2*l
  apply h a l hl (by dsimp [a]; omega)
  intro j hj hj'
  have hj2 : w.length-1-(j+l) < w.length := by dsimp [a] at hj hj'; omega
  have hj3 : w.length-1-j < w.length := by dsimp [a] at hj hj'; omega
  have he := hs (w.length-1-(j+l)) (by dsimp [a] at hj hj'; omega)
    (by dsimp [a] at hj hj'; omega)
  rw [show w.length-1-(j+l)+l = w.length-1-j by dsimp [a] at hj hj'; omega] at he
  rw [List.getElem?_reverse hj2, List.getElem?_reverse hj3,
      show w.length-1-(w.length-1-(j+l)) = j+l by dsimp [a] at hj hj'; omega,
      show w.length-1-(w.length-1-j) = j by dsimp [a] at hj hj'; omega] at he
  exact he.symm

theorem noPair_reverse {α : Type} (w : List α) (a b : α) (h : NoPair w a b) :
    NoPair w.reverse b a := by
  intro j hj hh
  rw [List.length_reverse] at hj
  have he1 := hh.1
  have he2 := hh.2
  rw [List.getElem?_reverse (by omega : j < w.length)] at he1
  rw [List.getElem?_reverse hj] at he2
  apply h (w.length-2-j) (by omega)
  exact ⟨by simpa only [show w.length-1-(j+1)=w.length-2-j by omega] using he2,
    by simpa only [show w.length-1-j=w.length-2-j+1 by omega] using he1⟩

theorem reverse_ins {α : Type} (w : List α) (b : Nat) (c : α) :
    (ins w b c).reverse = ins w.reverse (w.length-b) c := by
  unfold ins
  rw [List.reverse_append,List.reverse_cons,List.reverse_take,List.reverse_drop,List.append_assoc]
  rfl

theorem extreme_reverse {α : Type} (w : List α)
    (hex : ∀ b c, b ≤ w.length → ¬ SFIdx (ins w b c)) :
    ∀ b c, b ≤ w.reverse.length → ¬ SFIdx (ins w.reverse b c) := by
  intro b c hb hs
  have he := sf_reverse _ hs
  rw [reverse_ins,List.reverse_reverse] at he
  exact hex (w.reverse.length-b) c (by simp) he

/-- Missing bigrams also respect the order of last occurrences. -/
theorem missing_last {α : Type} (w : List α) (h : SFIdx w)
    (hex : ∀ b c, b ≤ w.length → ¬ SFIdx (ins w b c))
    (a b : α) (hab : a ≠ b) (hm : NoPair w a b)
    (j : Nat) (hj : j < w.length) (hx : w[j]? = some a) :
    ∃ i, j < i ∧ i < w.length ∧ w[i]? = some b := by
  have hrev : w.reverse[w.length-1-j]? = some a := by
    rw [List.getElem?_reverse (by omega : w.length-1-j<w.length),
      show w.length-1-(w.length-1-j)=j by omega,hx]
  obtain ⟨i,hi,he⟩ := missing_first w.reverse (sf_reverse w h)
    (extreme_reverse w hex) b a (fun e => hab e.symm) (noPair_reverse w a b hm)
    (w.length-1-j) (by simp; omega) hrev
  rw [List.getElem?_reverse (by omega : i<w.length)] at he
  exact ⟨w.length-1-i,by omega,by omega,he⟩


/-- On an extremal square-free word, the relation "equal or absent as an ordered
bigram" is reflexive, transitive and antisymmetric, for an arbitrary alphabet.
This packages the structural restriction without assuming finiteness. -/
theorem missing_partial_order {α : Type} (w : List α) (h : SFIdx w)
    (hex : ∀ b c, b ≤ w.length → ¬ SFIdx (ins w b c)) :
    (∀ a : α, a = a ∨ NoPair w a a) ∧
    (∀ a b c : α, (a = b ∨ NoPair w a b) → (b = c ∨ NoPair w b c) →
      a = c ∨ NoPair w a c) ∧
    (∀ a b : α, (a = b ∨ NoPair w a b) → (b = a ∨ NoPair w b a) → a = b) := by
  classical
  refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
  · intro a b c hab hbc
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    by_cases h1 : a = b
    · subst b
      exact Or.inr hbc
    by_cases h2 : b = c
    · subst c
      exact Or.inr hab
    exact Or.inr (missing_trans w h hex a b c h1 h2 hab hbc)
  · intro a b hab hba
    rcases hab with hab | hab
    · exact hab
    rcases hba with hba | hba
    · exact hba.symm
    apply Classical.byContradiction
    intro hne
    have ha : ∃ j, j < w.length ∧ w[j]? = some a := by
      apply Classical.byContradiction
      intro hn
      have hf : ∀ j, j < w.length → w[j]? ≠ some a := fun j hj he => hn ⟨j,hj,he⟩
      have hs := append_fresh w h a hf
      apply hex w.length a (Nat.le_refl _) 
      simpa [ins] using hs
    obtain ⟨j,hj,he⟩ := ha
    exact missing_antisym w h hex a b hne hab hba j hj he

end SadieSquareFree
