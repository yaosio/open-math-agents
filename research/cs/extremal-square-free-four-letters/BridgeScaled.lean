import OMAStatements.S_extremal_square_free_four_letters
import ScaledDirectCore
namespace SadieScaledBridge
open OMA.S_extremal_square_free_four_letters (SquareFree)
open SadieScaledCore (SF Scaled Witness)
lemma sq_iff {α : Type} (v : List α) (i l : ℕ) :
    (v.drop i).take l = (v.drop (i + l)).take l ↔ ∀ t, t < l → v[i + t]? = v[i + l + t]? := by
  constructor
  · intro h t ht
    have := congrArg (fun x : List α => x[t]?) h
    simpa [List.getElem?_take, List.getElem?_drop, ht] using this
  · intro h
    apply List.ext_getElem?
    intro t
    by_cases ht : t < l
    · simpa [List.getElem?_take, List.getElem?_drop, ht] using h t ht
    · simp [ht]
theorem sf_iff (w : List (Fin 4)) : SquareFree w ↔ SF w := by
  constructor
  · intro h i l hl hi hs
    refine h i (Finset.mem_range.2 (by omega)) l (Finset.mem_Icc.2 ⟨hl, by omega⟩) hi ((sq_iff w i l).2 ?_)
    intro t ht
    have he := hs (i+t) (by omega) (by omega)
    simpa only [show i+t+l=i+l+t by omega] using he
  · intro h i hi l hl hil he
    have hs := (sq_iff w i l).1 he
    refine h i l (Finset.mem_Icc.1 hl).1 hil ?_
    intro j hj hj'
    have ht := hs (j-i) (by omega)
    simpa only [show i+(j-i)=j by omega,show i+l+(j-i)=j+l by omega] using ht
/-- Reduction to two short-safe insertion choices in a proportional prefix. -/
theorem completeIfScaled
    (H : ∀ B : ℕ, 1 ≤ B → ∀ w : List (Fin 4), SquareFree w →
      5*B-1 ≤ w.length →
      ∃ p q : ℕ × Fin 4, p ≠ q ∧ p.1 ≤ B ∧ q.1 ≤ B ∧
        (∀ i l : ℕ, 1 ≤ l → l ≤ 2*B → i+2*l ≤ w.length+1 →
          ¬ ∀ t, t<l → (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
            (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?) ∧
        (∀ i l : ℕ, 1 ≤ l → l ≤ 2*B → i+2*l ≤ w.length+1 →
          ¬ ∀ t, t<l → (w.take q.1 ++ q.2 :: w.drop q.1)[i+t]? =
            (w.take q.1 ++ q.2 :: w.drop q.1)[i+l+t]?)) :
    ∀ w : List (Fin 4), SquareFree w →
      ∃ u v : List (Fin 4), ∃ a : Fin 4, w = u ++ v ∧ SquareFree (u ++ a :: v) := by
  have H' : ∀ w : List (Fin 4), SF w → Scaled w := by
    intro w hw B hB hn
    obtain ⟨p,q,hpq,hp,hq,hs,ht⟩ := H B hB w ((sf_iff w).2 hw) hn
    refine ⟨p,q,hpq,hp,hq,?_,?_⟩
    · intro l hl ⟨i,hl1,hi,he⟩
      exact hs i l hl1 hl hi he
    · intro l hl ⟨i,hl1,hi,he⟩
      exact ht i l hl1 hl hi he
  intro w hw
  obtain ⟨u,v,a,h,he⟩ := SadieScaledDirect.scaled_insertion H' w ((sf_iff w).1 hw)
  exact ⟨u,v,a,h,(sf_iff _).2 he⟩
end SadieScaledBridge
#print axioms SadieScaledBridge.completeIfScaled
