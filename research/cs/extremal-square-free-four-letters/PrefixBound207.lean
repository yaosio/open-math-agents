import SquareFreeH2
import Orig8Root
/- Research extension of nlhoahiep PR359333 using kernel-checked chunked prefix computations. -/
namespace SadieShort207
open OMA_ExtremalSquareFree_R1_H2 (Code Good code_succ left_end rename sure_spec dig dig_mod dig_div)
open OMA.R_extremal_square_free_four_letters_R1 (sq_iff ins_get)
def P8 : List (ℕ × ℕ) := [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3),(4,0),(4,1),(4,2),(4,3),(5,0),(5,1),(5,2),(5,3),(6,0),(6,1),(6,2),(6,3),(7,0),(7,1),(7,2),(7,3),(8,0),(8,1),(8,2),(8,3)]
lemma noSq_eq (X n b a : ℕ) : ∀ k, OrigPrefix.noSq X n b a k = OMA_ExtremalSquareFree_R1_H2.noSq X n b a k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [OrigPrefix.noSq, OMA_ExtremalSquareFree_R1_H2.noSq, ih]; rfl

lemma noSqs_eq (X n b L : ℕ) : ∀ a, OrigPrefix.noSqs X n b L a = OMA_ExtremalSquareFree_R1_H2.noSqs X n b L a := by
  intro a
  induction a with
  | zero => exact noSq_eq _ _ _ _ _
  | succ a ih => simp only [OrigPrefix.noSqs, OMA_ExtremalSquareFree_R1_H2.noSqs, ih, noSq_eq]

lemma sure_eq (L W m b c : ℕ) : OrigPrefix.sure L W m b c = OMA_ExtremalSquareFree_R1_H2.sure L W m b c := by
  simp only [OrigPrefix.sure, OMA_ExtremalSquareFree_R1_H2.sure, noSqs_eq]

lemma endsq_spec_new (w : List (Fin 4)) (m W : ℕ) (hw : Code w m W) : ∀ k, OrigPrefix.endsq W m k = true →
    ∃ i l, 1 ≤ l ∧ i + 2 * l ≤ w.length ∧ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]? := by
  intro k
  induction k with
  | zero => intro h; simp [OrigPrefix.endsq] at h
  | succ k ih =>
    intro h
    simp only [OrigPrefix.endsq, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · have h1 := Nat.le_of_ble_eq_true h1
      have h2 := Nat.eq_of_beq_eq_true h2
      refine ⟨m - 2 * (k + 1), k + 1, by omega, by have := hw.1; omega, fun j hj1 hj2 => ?_⟩
      obtain ⟨t, rfl⟩ : ∃ t, j = m - 2 * (k + 1) + t := ⟨j - (m - 2 * (k + 1)), by omega⟩
      have e := congrArg (fun x => dig x t) h2
      simp only [dig_mod _ _ _ (show t < k + 1 by omega), dig_div] at e
      have e1 := hw.2.2 (m - 2 * (k + 1) + t) (by omega)
      have e2 := hw.2.2 (m - (k + 1) + t) (by omega)
      rw [e, ← e2] at e1
      rw [show m - 2 * (k + 1) + t + (k + 1) = m - (k + 1) + t by omega]
      exact Option.map_injective Fin.val_injective e1
    · exact ih h

lemma scan_spec_new (L : ℕ) (w : List (Fin 4)) (m W : ℕ) (hw : Code w m W)
    (K : List (ℕ × ℕ) → ℕ → Bool) : ∀ P rest k, 1 ≤ k → (P ++ rest).Nodup →
      OrigPrefix.scan L W m K P rest k = true →
      ∃ S : Finset (ℕ × ℕ), (∀ p ∈ S, p ∈ P ∧ Good L w p) ∧ (k ≤ S.card ∨
        ∃ P' k', K P' k' = true ∧ 1 ≤ k' ∧ k ≤ S.card + k' ∧ P'.Nodup ∧ (∀ p ∈ P', p ∈ P ++ rest) ∧
          ∀ p ∈ P', p ∉ S) := by
  intro P
  induction P with
  | nil =>
    intro rest k hk hnd h
    exact ⟨∅, by simp, Or.inr ⟨rest, k, h, hk, by simp, by simpa using hnd, by simp, by simp⟩⟩
  | cons p P ih =>
    intro rest k hk hnd h
    simp only [OrigPrefix.scan] at h
    have hnd' : p ∉ P ++ rest ∧ (P ++ rest).Nodup := by simpa using hnd
    cases hs : OrigPrefix.sure L W m p.1 p.2 with
    | false =>
      rw [hs, cond_false] at h
      obtain ⟨S, h1, h2⟩ := ih (p :: rest) k hk (List.nodup_middle.2 (by simpa using hnd)) h
      refine ⟨S, fun q hq => ⟨List.mem_cons_of_mem _ (h1 q hq).1, (h1 q hq).2⟩, ?_⟩
      rcases h2 with h2 | ⟨P', k', a1, a2, a3, a4, a5, a6⟩
      · exact Or.inl h2
      · refine Or.inr ⟨P', k', a1, a2, a3, a4, fun q hq => ?_, a6⟩
        have := a5 q hq
        simp only [List.mem_append, List.mem_cons] at this ⊢
        tauto
    | true =>
      rw [hs, cond_true] at h
      have hsOld : OMA_ExtremalSquareFree_R1_H2.sure L W m p.1 p.2 = true := by rwa [← sure_eq]
      cases hk1 : Nat.beq k 1 with
      | true =>
        have := Nat.eq_of_beq_eq_true hk1
        exact ⟨{p}, by simpa using ⟨m, W, hw, hsOld⟩, Or.inl (by simp [this])⟩
      | false =>
        have hk2 := Nat.ne_of_beq_eq_false hk1
        rw [hk1, cond_false] at h
        obtain ⟨S, h1, h2⟩ := ih rest (k - 1) (by omega) hnd'.2 h
        have hpS : p ∉ S := fun hp => hnd'.1 (List.mem_append_left _ (h1 p hp).1)
        refine ⟨insert p S, fun q hq => ?_, ?_⟩
        · rcases Finset.mem_insert.1 hq with rfl | hq
          · exact ⟨List.mem_cons_self, m, W, hw, hsOld⟩
          · exact ⟨List.mem_cons_of_mem _ (h1 q hq).1, (h1 q hq).2⟩
        · rw [Finset.card_insert_of_notMem hpS]
          rcases h2 with h2 | ⟨P', k', a1, a2, a3, a4, a5, a6⟩
          · exact Or.inl (by omega)
          · refine Or.inr ⟨P', k', a1, a2, by omega, a4, fun q hq => ?_, fun q hq hq' => ?_⟩
            · exact List.mem_cons_of_mem _ (a5 q hq)
            · rcases Finset.mem_insert.1 hq' with rfl | h9
              · exact hnd'.1 (a5 q hq)
              · exact a6 q hq h9

lemma chk_spec (L : ℕ) (w : List (Fin 4))
    (hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]?) :
    ∀ f m W P k, 1 ≤ k → P.Nodup → Code w m W → OrigPrefix.chk L f m W P k = true →
      w.length < m + f ∨ ∃ S : Finset (ℕ × ℕ), k ≤ S.card ∧ ∀ p ∈ S, p ∈ P ∧ Good L w p := by
  intro f
  induction f with
  | zero => intro m W P k _ _ _ h; simp [OrigPrefix.chk] at h
  | succ f ih =>
    intro m W P k hk hnd hw h
    simp only [OrigPrefix.chk] at h
    obtain ⟨S, h1, h2⟩ := scan_spec_new L w m W hw _ P [] k hk (by simpa using hnd) h
    rcases h2 with h2 | ⟨P', k', a1, a2, a3, a4, a5, a6⟩
    · exact Or.inr ⟨S, h2, h1⟩
    rcases Nat.lt_or_ge m w.length with hm | hm
    swap
    · exact Or.inl (by omega)
    have hc := code_succ w m W hw hm
    have key : (OrigPrefix.endsq (W + (w[m]).val * 4 ^ m) (m + 1) ((m+1)/2) ||
        OrigPrefix.chk L f (m + 1) (W + (w[m]).val * 4 ^ m) P' k') = true := by
      simp only [Bool.and_eq_true] at a1
      generalize w[m] = c
      fin_cases c
      · exact a1.1
      · exact a1.2.1
      · exact a1.2.2.1
      · exact a1.2.2.2
    rcases Bool.or_eq_true_iff.1 key with h5 | h5
    · obtain ⟨i, l, b1, b2, b3⟩ := endsq_spec_new w _ _ hc ((m+1)/2) h5
      exact absurd b3 (hsq i l b1 b2)
    · rcases ih (m + 1) _ P' k' a2 a4 hc h5 with h6 | ⟨S', h6, h7⟩
      · exact Or.inl (by omega)
      · right
        refine ⟨S ∪ S', ?_, fun p hp => ?_⟩
        · rw [Finset.card_union_of_disjoint]
          · omega
          · exact Finset.disjoint_left.2 (fun p hp hp' => a6 p (h7 p hp').1 hp)
        · rcases Finset.mem_union.1 hp with hp | hp
          · exact h1 p hp
          · exact ⟨by simpa using a5 p (h7 p hp).1, (h7 p hp).2⟩


lemma short_norm (w : List (Fin 4))
    (hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]?)
    (hn : w.length < 207)
    (hex : ∀ b (c : Fin 4), b ≤ w.length → ∃ i l, 1 ≤ l ∧ i + 2 * l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take b ++ c :: w.drop b)[i + t]? = (w.take b ++ c :: w.drop b)[i + l + t]?)
    (hst : (w[0]? = some 0 ∧ w[1]? = some 1) ∧
      (w[2]? = some 2 ∨ (w[2]? = some 0 ∧ w[3]? = some 2))) : False := by
  classical
  have h105 : 105 ≤ w.length := by
    by_contra hbad
    exact OMA_ExtremalSquareFree_R1_H2.short_all w hsq (by omega) hex
  have h15 : 15 ≤ w.length := by
    have := left_end w hsq 0 1 le_rfl (({0} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin 4)))
      ⟨(0, 0), by simp⟩ (by
        rintro ⟨b, c⟩ hp
        obtain rfl : 0 = b := by simpa using hp
        obtain ⟨i, l, h1, h2, h3⟩ := hex 0 c (by omega)
        exact ⟨le_rfl, by omega, i, l, by omega, h2, h3⟩)
    simp only [Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hS : ∃ S : Finset (ℕ × ℕ), 6 ≤ S.card ∧ ∀ p ∈ S, p ∈ P8 ∧ Good 10 w p := by
    obtain ⟨⟨h0, h1⟩, h2 | ⟨h2, h3⟩⟩ := hst
    · have hc : Code w 3 36 := by
        refine ⟨by omega, by norm_num, fun i hi => ?_⟩
        interval_cases i
        · rw [h0]; rfl
        · rw [h1]; rfl
        · rw [h2]; rfl
      rcases chk_spec 10 w hsq 25 3 36 P8 6 (by norm_num) (by decide) hc OrigPrefix.node_012 with h | h
      · omega
      · exact h
    · have hc : Code w 4 132 := by
        refine ⟨by omega, by norm_num, fun i hi => ?_⟩
        interval_cases i
        · rw [h0]; rfl
        · rw [h1]; rfl
        · rw [h2]; rfl
        · rw [h3]; rfl
      rcases chk_spec 10 w hsq 24 4 132 P8 6 (by norm_num) (by decide) hc OrigPrefix.node_0102 with h | h
      · omega
      · exact h
  obtain ⟨S, hS1, hS2⟩ := hS
  have hP : ∀ p ∈ P8, p.1 ≤ 8 ∧ p.2 < 4 := by decide
  set T := (Finset.range 9 ×ˢ (Finset.univ : Finset (Fin 4))).filter
    (fun q => ((q.1, q.2.val) : ℕ × ℕ) ∈ S) with hTdef
  have hsub : S ⊆ T.image (fun q => (q.1, q.2.val)) := by
    intro p hp
    obtain ⟨h1, h2⟩ := hP p (hS2 p hp).1
    refine Finset.mem_image.2 ⟨(p.1, ⟨p.2, h2⟩), ?_, rfl⟩
    simp only [hTdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
    exact ⟨⟨by omega, trivial⟩, hp⟩
  have hTc : 6 ≤ T.card :=
    hS1.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have := left_end w hsq 8 3 (by norm_num) T (Finset.card_pos.1 (by omega)) (by
    rintro ⟨b, c⟩ hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    have hb : b < 9 := Finset.mem_range.1 (Finset.mem_product.1 hp1).1
    obtain ⟨m, W, hc, hs⟩ := (hS2 _ hp2).2
    obtain ⟨i, l, h1, h2, h3⟩ := hex b c (by omega)
    refine ⟨by simp only; omega, by simp only; omega, i, l, ?_, h2, h3⟩
    by_contra hl
    -- a short square meets the inserted letter, or it is a square of `w`
    rcases Nat.lt_or_ge b i with h4 | h4
    · refine hsq (i - 1) l h1 (by omega) (fun j hj1 hj2 => ?_)
      have := h3 (j + 1 - i) (by omega)
      rw [ins_get w b c (by omega), ins_get w b c (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
      rwa [show i + (j + 1 - i) - 1 = j by omega, show i + l + (j + 1 - i) - 1 = j + l by omega]
        at this
    rcases Nat.lt_or_ge b (i + 2 * l) with h5 | h5
    · exact sure_spec w 10 m W b c hc hs i l h1 (by omega) h4 h5 h3
    · refine hsq i l h1 (by omega) (fun j hj1 hj2 => ?_)
      have := h3 (j - i) (by omega)
      rw [ins_get w b c (by omega), ins_get w b c (by omega), if_pos (by omega),
        if_pos (by omega)] at this
      rwa [show i + (j - i) = j by omega, show i + l + (j - i) = j + l by omega] at this)
  have h2 : 2 ^ 6 ≤ 2 ^ T.card := Nat.pow_le_pow_right (by norm_num) hTc
  omega


lemma short_all (w : List (Fin 4))
    (hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]?)
    (hn : w.length < 207)
    (hex : ∀ b (c : Fin 4), b ≤ w.length → ∃ i l, 1 ≤ l ∧ i + 2 * l ≤ w.length + 1 ∧
      ∀ t, t < l → (w.take b ++ c :: w.drop b)[i + t]? = (w.take b ++ c :: w.drop b)[i + l + t]?) :
    False := by
  classical
  have h15 : 15 ≤ w.length := by
    have := left_end w hsq 0 1 le_rfl (({0} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin 4)))
      ⟨(0, 0), by simp⟩ (by
        rintro ⟨b, c⟩ hp
        obtain rfl : 0 = b := by simpa using hp
        obtain ⟨i, l, h1, h2, h3⟩ := hex 0 c (by omega)
        exact ⟨le_rfl, by omega, i, l, by omega, h2, h3⟩)
    simp only [Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
    omega
  have g : ∀ i (h : i < 4), w[i]? = some (w[i]'(by omega)) := fun i h =>
    List.getElem?_eq_getElem (by omega)
  have n1 : ∀ i (h : i < 3), w[i]'(by omega) ≠ w[i + 1]'(by omega) := by
    intro i h he
    refine hsq i 1 le_rfl (by omega) (fun j hj1 hj2 => ?_)
    obtain rfl : j = i := by omega
    rw [g j (by omega), g (j + 1) (by omega), he]
  -- the general step: rename by `σ`
  have key : ∀ σ : Equiv.Perm (Fin 4), ((σ w[0] = 0 ∧ σ w[1] = 1) ∧
      (σ w[2] = 2 ∨ (σ w[2] = 0 ∧ σ w[3] = 2))) → False := by
    intro σ hσ
    have hm : ∀ j : ℕ, (w.map σ)[j]? = w[j]?.map σ := fun j => List.getElem?_map
    refine short_norm (w.map σ) ?_ (by simpa using hn) ?_ ?_
    · intro i l h1 h2 h
      rw [List.length_map] at h2
      refine hsq i l h1 h2 (fun j hj1 hj2 => ?_)
      have := h j hj1 hj2
      rw [hm, hm] at this
      exact Option.map_injective σ.injective this
    · intro b c hb
      rw [List.length_map] at hb
      obtain ⟨i, l, h1, h2, h3⟩ := hex b (σ.symm c) hb
      refine ⟨i, l, h1, by simpa using h2, fun t ht => ?_⟩
      have e : (w.map σ).take b ++ c :: (w.map σ).drop b =
          (w.take b ++ σ.symm c :: w.drop b).map σ := by simp
      rw [e, List.getElem?_map, List.getElem?_map, h3 t ht]
    · simp only [hm, g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega),
        Option.map_some, Option.some.injEq]
      exact hσ
  by_cases h02 : w[0] = w[2]
  · have h13 : w[1] ≠ w[3] := by
      intro he
      refine hsq 0 2 (by omega) (by omega) (fun j hj1 hj2 => ?_)
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [g 0 (by omega), g 2 (by omega), h02]
      · rw [g 1 (by omega), g 3 (by omega), he]
    obtain ⟨σ, a1, a2, a3⟩ := rename w[0] w[1] w[3] (n1 0 (by omega))
      (h02 ▸ n1 2 (by omega)) h13
    exact key σ ⟨⟨a1, a2⟩, Or.inr ⟨h02 ▸ a1, a3⟩⟩
  · obtain ⟨σ, a1, a2, a3⟩ := rename w[0] w[1] w[2] (n1 0 (by omega)) h02 (n1 1 (by omega))
    exact key σ ⟨⟨a1, a2⟩, Or.inl a3⟩

open OMA.S_extremal_square_free_four_letters in
/-- No square-free word with fewer than `207` letters is extremal. -/
theorem short (w : List (Fin 4)) (hw : SquareFree w) (hn : w.length < 207) :
    ∃ u v : List (Fin 4), ∃ a : Fin 4, w = u ++ v ∧ SquareFree (u ++ a :: v) := by
  by_contra hcon
  have hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]? := by
    intro i l h1 h3 h
    refine hw i (Finset.mem_range.2 (by omega)) l (Finset.mem_Icc.2 ⟨h1, by omega⟩) h3 ?_
    rw [sq_iff]
    intro t ht
    have := h (i + t) (by omega) (by omega)
    rwa [show i + t + l = i + l + t by omega] at this
  refine short_all w hsq hn (fun b c hb => ?_)
  by_contra hno
  refine hcon ⟨w.take b, w.drop b, c, (List.take_append_drop _ _).symm, ?_⟩
  have hlen : (w.take b ++ c :: w.drop b).length = w.length + 1 := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
    omega
  intro i hi l hl hil heq
  rw [hlen] at hil
  exact hno ⟨i, l, (Finset.mem_Icc.1 hl).1, hil, (sq_iff _ _ _).1 heq⟩


end SadieShort207
#print axioms SadieShort207.short

