import MissingBigramsCore
import ScaledCore
/- Two-witness specialization of nlhoahiep's accepted left_end proof, PR359333.
   This eliminates the abstract doubling assumption in ScaledCore. -/
namespace SadieScaledDirect
open SadieScaledCore
open SadieSquareFree (ins_get)
theorem exI (w : List (Fin 4))
    (hsq : ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]?)
    (b : Nat) (c : Fin 4) (hb : b ≤ w.length) (i l : Nat) (hl : b < l) (hi : i + 2 * l ≤ w.length + 1)
    (h : ∀ t, t < l → (w.take b ++ c :: w.drop b)[i + t]? = (w.take b ++ c :: w.drop b)[i + l + t]?) :
    i ≤ b ∧ (∀ j, i ≤ j → j < b → w[j]? = w[j + l - 1]?) ∧
      (∀ j, b ≤ j → j + 1 < i + l → w[j]? = w[j + l]?) ∧ some c = w[b + l - 1]? := by
  have h' : ∀ j, i ≤ j → j < i + l → (if j < b then w[j]? else if j = b then some c else w[j - 1]?) =
      (if j + l < b then w[j + l]? else if j + l = b then some c else w[j + l - 1]?) := by
    intro j h1 h2
    have := h (j - i) (by omega)
    rwa [ins_get w b c hb, ins_get w b c hb, show i + (j - i) = j by omega,
      show i + l + (j - i) = j + l by omega] at this
  rcases Nat.lt_or_ge b i with h1 | h1
  · refine absurd (fun j hj1 hj2 => ?_) (hsq (i - 1) l (by omega) (by omega))
    have := h' (j + 1) (by omega) (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    rwa [show j + 1 - 1 = j by omega, show j + 1 + l - 1 = j + l by omega] at this
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro j hj1 hj2
    have := h' j hj1 (by omega)
    rwa [if_pos hj2, if_neg (by omega), if_neg (by omega)] at this
  · intro j hj1 hj2
    have := h' (j + 1) (by omega) (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    rwa [show j + 1 - 1 = j by omega, show j + 1 + l - 1 = j + l by omega] at this
  · have := h' b h1 (by omega)
    rwa [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)] at this


theorem samePeriod (w : List (Fin 4)) (h : SF w)
    (B b b' i i' l : Nat) (hB : 2*B+1 ≤ l) (hb : b ≤ B) (hb' : b' ≤ B)
    (hi : i ≤ b) (hi' : i' ≤ b')
    (hn : i+2*l ≤ w.length+1) (hn' : i'+2*l ≤ w.length+1)
    (hR : ∀ j, b ≤ j → j+1 < i+l → w[j]? = w[j+l]?)
    (hL' : ∀ j, i' ≤ j → j<b' → w[j]? = w[j+l-1]?)
    (hR' : ∀ j, b' ≤ j → j+1 < i'+l → w[j]? = w[j+l]?) :
    ¬ b < b' := by
  intro hlt
  rcases Nat.lt_or_ge i' b' with h1 | h1
  · have e1 := hL' (b'-1) (by omega) (by omega)
    have e2 := hR (b'-1) (by omega) (by omega)
    refine h (b'-1+l-1) 1 (by omega) (by omega) (fun j hj1 hj2 => ?_)
    have hj : j=b'-1+l-1 := by omega
    subst j
    rw [← e1,e2]
    congr 1
    omega
  · refine h (b'-1) l (by omega) (by omega) (fun j hj1 hj2 => ?_)
    rcases Nat.lt_or_ge j b' with h2 | h2
    · exact hR j (by omega) (by omega)
    · exact hR' j h2 (by omega)

theorem separated (w : List (Fin 4)) (h : SF w) (B b b' i i' l l' : Nat)
    (hB : 2*B+1 ≤ l) (hlt : l<l') (hb : b≤B) (hb' : b'≤B)
    (hi : i≤b) (hi' : i'≤b')
    (hn : i+2*l≤w.length+1) (hn' : i'+2*l'≤w.length+1)
    (hR : ∀ j, b≤j → j+1<i+l → w[j]?=w[j+l]?)
    (hR' : ∀ j, b'≤j → j+1<i'+l' → w[j]?=w[j+l']?) :
    2*l ≤ l'+B := by
  apply Classical.byContradiction
  intro hbad
  refine h (B+l) (l'-l) (by omega) (by omega) (fun j hj1 hj2 => ?_)
  have e1 := hR (j-l) (by omega) (by omega)
  have e2 := hR' (j-l) (by omega) (by omega)
  rw [show j-l+l=j by omega] at e1
  rw [show j-l+l'=j+(l'-l) by omega] at e2
  rw [← e1,e2]

theorem doublingTwo_proved (w : List (Fin 4)) (h : SF w) : DoublingTwo w := by
  intro B p q hpq hp hq hpw hqw lp lq hlp hlq hwp hwq
  obtain ⟨i,_,hni,he⟩ := hwp
  obtain ⟨i',_,hni',he'⟩ := hwq
  obtain ⟨hI,hL,hR,hc⟩ := exI w h p.1 p.2 hpw i lp (by omega) hni he
  obtain ⟨hI',hL',hR',hc'⟩ := exI w h q.1 q.2 hqw i' lq (by omega) hni' he'
  have hneq : lp ≠ lq := by
    intro eq
    subst lq
    have h1 := samePeriod w h B p.1 q.1 i i' lp hlp hp hq hI hI' hni hni' hR hL' hR'
    have h2 := samePeriod w h B q.1 p.1 i' i lp hlq hq hp hI' hI hni' hni hR' hL hR
    have hg : p.1=q.1 := by omega
    have hc2 : p.2=q.2 := by
      rw [hg,←hc'] at hc
      exact Option.some.inj hc
    exact hpq (Prod.ext hg hc2)
  rcases Nat.lt_or_ge lp lq with hlt | hge
  · have hsep := separated w h B p.1 q.1 i i' lp lq hlp hlt hp hq hI hI' hni hni' hR hR'
    omega
  · have hlt' : lq<lp := by omega
    have hsep := separated w h B q.1 p.1 i' i lq lp hlq hlt' hq hp hI' hI hni' hni hR' hR
    omega

theorem scaled_complete (w : List (Fin 4)) (h : SF w) (hn : 4 ≤ w.length) (hS : Scaled w) : Ext w :=
  scaled_reduction w hn (doublingTwo_proved w h) hS

theorem fresh4 : ∀ a b c : Fin 4, ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by decide +kernel

theorem short_ext (w : List (Fin 4)) (h : SF w) (hn : w.length < 4) : Ext w := by
  have hf : ∃ d : Fin 4, ∀ j, j < w.length → w[j]? ≠ some d := by
    cases w with
    | nil => exact ⟨0,by simp⟩
    | cons a t =>
      cases t with
      | nil =>
        obtain ⟨d,hd,_,_⟩ := fresh4 a a a
        refine ⟨d,fun j hj => ?_⟩
        have : j=0 := by simp at hj; omega
        subst j
        simpa using Ne.symm hd
      | cons b t =>
        cases t with
        | nil =>
          obtain ⟨d,ha,hb,_⟩ := fresh4 a b b
          refine ⟨d,fun j hj => ?_⟩
          have : j=0 ∨ j=1 := by simp at hj; omega
          rcases this with rfl|rfl
          · simpa using Ne.symm ha
          · simpa using Ne.symm hb
        | cons c t =>
          cases t with
          | nil =>
            obtain ⟨d,ha,hb,hc⟩ := fresh4 a b c
            refine ⟨d,fun j hj => ?_⟩
            have : j=0 ∨ j=1 ∨ j=2 := by simp at hj; omega
            rcases this with rfl|rfl|rfl
            · simpa using Ne.symm ha
            · simpa using Ne.symm hb
            · simpa using Ne.symm hc
          | cons e t =>
            simp at hn; omega
  obtain ⟨d,hd⟩ := hf
  have he := SadieSquareFree.append_fresh w h d hd
  refine ⟨(w.length,d),Nat.le_refl _,fun l hl => ?_⟩
  obtain ⟨i,h1,h2,h3⟩ := hl
  simp at h3
  apply he i l h1 (by simp; omega)
  intro j hj hj'
  have hh := h3 (j-i) (by omega)
  simpa only [show i+(j-i)=j by omega, show i+l+(j-i)=j+l by omega] using hh

theorem scaled_complete_all (H : ∀ w : List (Fin 4), SF w → Scaled w) :
    ∀ w : List (Fin 4), SF w → Ext w := by
  intro w h
  by_cases hn : 4 ≤ w.length
  · exact scaled_complete w h hn (H w h)
  · exact short_ext w h (by omega)

theorem scaled_insertion (H : ∀ w : List (Fin 4), SF w → Scaled w) :
    ∀ w : List (Fin 4), SF w →
      ∃ u v : List (Fin 4), ∃ a : Fin 4, w = u ++ v ∧ SF (u ++ a :: v) := by
  intro w hw
  obtain ⟨p,hp,he⟩ := scaled_complete_all H w hw
  refine ⟨w.take p.1,w.drop p.1,p.2,(List.take_append_drop _ _).symm,?_⟩
  intro i l hl hi hs
  have hlen : (w.take p.1 ++ p.2 :: w.drop p.1).length = w.length+1 := by
    simp [hp]; omega
  rw [hlen] at hi
  apply he l
  refine ⟨i,hl,hi,fun t ht => ?_⟩
  have hh := hs (i+t) (by omega) (by omega)
  simpa only [show i+t+l=i+l+t by omega] using hh
end SadieScaledDirect
#print axioms SadieScaledDirect.doublingTwo_proved
#print axioms SadieScaledDirect.scaled_complete

#print axioms SadieScaledDirect.scaled_insertion
