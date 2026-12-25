import OMAReductions.R_extremal_square_free_four_letters_R1
import SquareFreeH2
/- Research draft, not submitted. Reuse nlhoahiep's accepted left_end lemma (PR359333).
   Much weaker-looking scale-proportional prefix criterion in place of global density H1. -/
namespace SadieScaledPrefix
open OMA.S_extremal_square_free_four_letters
open OMA.R_extremal_square_free_four_letters_R1 (sq_iff)
open OMA_ExtremalSquareFree_R1_H2 (left_end short)

def SafeUpTo (w : List (Fin 4)) (B : ℕ) (p : ℕ × Fin 4) : Prop :=
  ∀ i l : ℕ, 1 ≤ l → l ≤ 2*B → i+2*l ≤ w.length+1 →
    ¬ ∀ t, t<l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
      (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?

def ScaledPrefix : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∀ w : List (Fin 4), SquareFree w →
    5*B-1 ≤ w.length →
    ∃ p q : ℕ × Fin 4, p ≠ q ∧ p.1 ≤ B ∧ q.1 ≤ B ∧
      SafeUpTo w B p ∧ SafeUpTo w B q

theorem completeIfScaled (H : ScaledPrefix) :
    ∀ w : List (Fin 4), SquareFree w →
      ∃ u v : List (Fin 4), ∃ a : Fin 4, w = u ++ v ∧ SquareFree (u ++ a :: v) := by
  intro w hw
  by_cases hn : w.length < 105
  · exact short w hw hn
  by_contra hcon
  have hsq : ∀ i l, 1 ≤ l → i + 2*l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]? := by
    intro i l h1 h3 h
    refine hw i (Finset.mem_range.2 (by omega)) l (Finset.mem_Icc.2 ⟨h1, by omega⟩) h3 ?_
    rw [sq_iff]
    intro t ht
    have := h (i+t) (by omega) (by omega)
    rwa [show i+t+l = i+l+t by omega] at this
  have hex : ∀ b (c : Fin 4), b ≤ w.length → ∃ i l, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧
      ∀ t, t<l → (w.take b ++ c :: w.drop b)[i+t]? =
        (w.take b ++ c :: w.drop b)[i+l+t]? := by
    intro b c hb
    by_contra hno
    refine hcon ⟨w.take b, w.drop b, c, (List.take_append_drop _ _).symm, ?_⟩
    have hlen : (w.take b ++ c :: w.drop b).length = w.length+1 := by
      simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
      omega
    intro i hi l hl hil heq
    rw [hlen] at hil
    exact hno ⟨i,l,(Finset.mem_Icc.1 hl).1,hil,(sq_iff _ _ _).1 heq⟩
  let B := (w.length+1)/5
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  have hB2 : 5*B-1 ≤ w.length := by dsimp [B]; omega
  have hB3 : w.length+1 ≤ 5*B+4 := by dsimp [B]; omega
  obtain ⟨p,q,hneq,hp,hq,hs,hq'⟩ := H B hB1 w hw hB2
  let T : Finset (ℕ × Fin 4) := {p,q}
  have hTcard : T.card = 2 := by simp [T,hneq]
  have hTne : T.Nonempty := ⟨p, by simp [T]⟩
  have hT : ∀ r ∈ T, r.1 ≤ B ∧ r.1 ≤ w.length ∧ ∃ i l, B+(B+1) ≤ l ∧
      i+2*l ≤ w.length+1 ∧ ∀ t, t<l →
        (w.take r.1 ++ r.2 :: w.drop r.1)[i+t]? =
        (w.take r.1 ++ r.2 :: w.drop r.1)[i+l+t]? := by
    intro r hr
    have hr' : r=p ∨ r=q := by simpa [T] using hr
    have hle : r.1 ≤ B := hr'.elim (fun e => e.symm ▸ hp) (fun e => e.symm ▸ hq)
    have hg : SafeUpTo w B r := hr'.elim (fun e => e.symm ▸ hs) (fun e => e.symm ▸ hq')
    obtain ⟨i,l,hl,hi,he⟩ := hex r.1 r.2 (by omega)
    have hlong : B+(B+1) ≤ l := by
      by_contra hbad
      exact hg i l hl (by omega) hi he
    exact ⟨hle,by omega,i,l,hlong,hi,he⟩
  have hbound := left_end w hsq B (B+1) (by omega) T hTne hT
  rw [hTcard] at hbound
  norm_num at hbound
  omega
end SadieScaledPrefix
#print axioms SadieScaledPrefix.completeIfScaled
