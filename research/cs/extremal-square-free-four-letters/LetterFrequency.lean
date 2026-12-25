import OMAReductions.R_extremal_square_free_four_letters_R1

namespace SadieLetterFrequency
open OMA.R_extremal_square_free_four_letters_R1 (ins_get tail sq_iff)

/-- In a previously square-free word, any newly created square must contain the insertion.
Its matching letter in the old word is within the half-length of the gap. -/
lemma near_occ {α : Type} (w : List α)
    (hsq : ∀ i l, 1 ≤ l → i + 2*l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?)
    (b : ℕ) (c : α) (hb : b ≤ w.length) (i l : ℕ)
    (hl : 1 ≤ l) (hi : i+2*l ≤ w.length+1)
    (he : ∀ t, t<l → (w.take b ++ c :: w.drop b)[i+t]? =
      (w.take b ++ c :: w.drop b)[i+l+t]?) :
    ∃ j, j < w.length ∧ w[j]? = some c ∧ j+1 ≤ b+l ∧ b ≤ j+l := by
  have he' : ∀ j, i ≤ j → j < i+l →
      (w.take b ++ c :: w.drop b)[j]? =
      (w.take b ++ c :: w.drop b)[j+l]? := by
    intro j hj hj'
    have h := he (j-i) (by omega)
    simpa only [show i+(j-i)=j by omega,show i+l+(j-i)=j+l by omega] using h
  by_cases h1 : b < i
  · exfalso
    apply hsq (i-1) l hl (by omega)
    intro j hj hj'
    have h := he' (j+1) (by omega) (by omega)
    rw [ins_get w b c hb, ins_get w b c hb,
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
    simpa only [show j+1-1=j by omega,show j+1+l-1=j+l by omega] using h
  by_cases h2 : b < i+l
  · have h := he' b (by omega) h2
    rw [ins_get w b c hb,ins_get w b c hb,
      if_neg (by omega),if_pos rfl,if_neg (by omega),if_neg (by omega)] at h
    exact ⟨b+l-1,by omega,h.symm,by omega,by omega⟩
  by_cases h3 : b < i+2*l
  · have h := he' (b-l) (by omega) (by omega)
    rw [ins_get w b c hb,ins_get w b c hb,
      if_pos (by omega),show b-l+l=b by omega,if_neg (by omega),if_pos rfl] at h
    exact ⟨b-l,by omega,h,by omega,by omega⟩
  · exfalso
    apply hsq i l hl (by omega)
    intro j hj hj'
    have h := he' j hj hj'
    rwa [ins_get w b c hb,ins_get w b c hb,if_pos (by omega),if_pos (by omega)] at h

/-- A rare letter guarantees a legal insertion, using the published tail bound.
For every m ≥ 2, impossibility of inserting the designated letter forces this
frequency inequality. The bound is uniform in word length. -/
theorem frequency_charge (w : List (Fin 4)) (c : Fin 4) (m : ℕ) (hm : 2 ≤ m)
    (hsq : ∀ i l, 1 ≤ l → i + 2*l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?)
    (hex : ∀ b, b ≤ w.length → ∃ i l, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧
      ∀ t, t<l → (w.take b ++ c :: w.drop b)[i+t]? =
        (w.take b ++ c :: w.drop b)[i+l+t]?) :
    m*(w.length+1) ≤ 2*m*(m-1)*((Finset.range w.length).filter fun j => w[j]? = some c).card + 80*w.length := by
  classical
  let F := (Finset.range w.length).filter fun j => w[j]? = some c
  let Near := F.biUnion fun j => Finset.Icc (j+1-(m-1)) (j+(m-1))
  let Far := Finset.range (w.length+1) \ Near
  let T := Far.image fun b => (b,c)
  have hNear : Near.card ≤ F.card*(2*(m-1)) := by
    unfold Near
    calc
      _ ≤ ∑ j ∈ F, (Finset.Icc (j+1-(m-1)) (j+(m-1))).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ F, 2*(m-1) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Nat.card_Icc]
        omega
      _ = _ := by simp [Finset.sum_const]
  have hT : ∀ p ∈ T, p.1 ≤ w.length ∧ ∃ i l, m ≤ l ∧ i+2*l ≤ w.length+1 ∧
      ∀ t, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
        (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]? := by
    intro p hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.1 hp
    have hbn : b ≤ w.length := by
      exact Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_sdiff.1 hb).1)
    obtain ⟨i,l,hl,hi,he⟩ := hex b hbn
    have hlong : m ≤ l := by
      by_contra hn
      obtain ⟨j,hj,hc,h1,h2⟩ := near_occ w hsq b c hbn i l hl hi he
      exact (Finset.mem_sdiff.1 hb).2 (Finset.mem_biUnion.2
        ⟨j,Finset.mem_filter.2 ⟨Finset.mem_range.2 hj,hc⟩,Finset.mem_Icc.2 ⟨by omega,by omega⟩⟩)
    exact ⟨hbn,i,l,hlong,hi,he⟩
  have ht := tail w hsq m hm T hT
  have hcT : T.card = Far.card := by
    unfold T
    exact Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)
  rw [hcT] at ht
  have hcover : w.length+1 ≤ Far.card+Near.card := by
    have hu : Finset.range (w.length+1) ⊆ Far ∪ Near := by
      intro x hx
      by_cases hn : x ∈ Near
      · exact Finset.mem_union.2 (Or.inr hn)
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_sdiff.2 ⟨hx,hn⟩))
    have h := (Finset.card_le_card hu).trans (Finset.card_union_le Far Near)
    simpa using h
  calc
    m*(w.length+1) ≤ m*(Far.card+Near.card) := Nat.mul_le_mul_left _ hcover
    _ = m*Far.card+m*Near.card := Nat.mul_add _ _ _
    _ ≤ 80*w.length+m*(F.card*(2*(m-1))) := Nat.add_le_add ht (Nat.mul_le_mul_left _ hNear)
    _ = _ := by dsimp [F]; ac_rfl

theorem frequency_636 (w : List (Fin 4)) (c : Fin 4)
    (hsq : ∀ i l, 1 ≤ l → i + 2*l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?)
    (hex : ∀ b, b ≤ w.length → ∃ i l, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧
      ∀ t, t<l → (w.take b ++ c :: w.drop b)[i+t]? =
        (w.take b ++ c :: w.drop b)[i+l+t]?) :
    w.length+2 ≤ 636*((Finset.range w.length).filter fun j => w[j]? = some c).card := by
  have h := frequency_charge w c 160 (by decide) hsq hex
  norm_num at h
  omega

/-- A letter-free interval cannot be too long in an extremal word:
the interior insertion gaps need long square witnesses. -/
theorem long_gap_charge (w : List (Fin 4)) (c : Fin 4) (m a r : ℕ) (hm : 2 ≤ m)
    (har : a+r ≤ w.length)
    (habs : ∀ j, a ≤ j → j < a+r → w[j]? ≠ some c)
    (hsq : ∀ i l, 1 ≤ l → i + 2*l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?)
    (hex : ∀ b, b ≤ w.length → ∃ i l, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧
      ∀ t, t<l → (w.take b ++ c :: w.drop b)[i+t]? =
        (w.take b ++ c :: w.drop b)[i+l+t]?) :
    m*(r+3-2*m) ≤ 80*w.length := by
  classical
  by_cases hr : 2*m ≤ r+3
  · let T := (Finset.Icc (a+m-1) (a+r+1-m)).image fun b => (b,c)
    have hT : ∀ p ∈ T, p.1 ≤ w.length ∧ ∃ i l, m ≤ l ∧ i+2*l ≤ w.length+1 ∧
        ∀ t, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
          (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]? := by
      intro p hp
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.1 hb
      have hbn : b ≤ w.length := by omega
      obtain ⟨i,l,hl,hi,he⟩ := hex b hbn
      have hlong : m ≤ l := by
        by_contra hn
        obtain ⟨j,hj,hc,h3,h4⟩ := near_occ w hsq b c hbn i l hl hi he
        exact habs j (by omega) (by omega) hc
      exact ⟨hbn,i,l,hlong,hi,he⟩
    have ht := tail w hsq m hm T hT
    have hcT : T.card = r+3-2*m := by
      unfold T
      rw [Finset.card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he), Nat.card_Icc]
      omega
    rwa [hcT] at ht
  · have : r+3-2*m = 0 := by omega
    simp [this]


/-- In particular, every letter-free interval of length at least five is
O(sqrt(word length)) in an extremal word, with the explicit constant below. -/
theorem long_gap_square_bound (w : List (Fin 4)) (c : Fin 4) (a r : ℕ) (hr : 5 ≤ r)
    (har : a+r ≤ w.length)
    (habs : ∀ j, a ≤ j → j < a+r → w[j]? ≠ some c)
    (hsq : ∀ i l, 1 ≤ l → i + 2*l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?)
    (hex : ∀ b, b ≤ w.length → ∃ i l, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧
      ∀ t, t<l → (w.take b ++ c :: w.drop b)[i+t]? =
        (w.take b ++ c :: w.drop b)[i+l+t]?) :
    (r+3)^2 ≤ 640*w.length+9 := by
  let m := (r+3)/4
  let t := (r+3)%4
  have hm : 2 ≤ m := by dsimp [m]; omega
  have ht : t ≤ 3 := by dsimp [t]; omega
  have hrm : r+3 = 4*m+t := by dsimp [m,t]; omega
  have hsub : r+3-2*m = 2*m+t := by omega
  have h := long_gap_charge w c m a r hm har habs hsq hex
  rw [hsub] at h
  rw [hrm]
  have ht2 : t*t ≤ 3*3 := Nat.mul_le_mul ht ht
  nlinarith


end SadieLetterFrequency
#print axioms SadieLetterFrequency.frequency_charge
#print axioms SadieLetterFrequency.frequency_636

#print axioms SadieLetterFrequency.long_gap_charge

#print axioms SadieLetterFrequency.long_gap_square_bound
