import WeightedProjection
import PairedTransfer
namespace SelectionProjection
open Finset

/-- A designated key below the answer costs one extra comparison.
The trace budget already excludes the first comparison with the removed
maximum. A later mandatory comparison is charged only on low-marker inputs. -/
theorem marked_upper_deletion {n : ℕ} (x : Fin (n+1)) (a fallback : Fin n)
    (k b : ℕ) (hk : k<n) (t : Tree (n+1))
    (h : selectsWithin t (fun i j => i=x.succAbove a ∧ j=x) k b) :
    ∃ u : Tree n, ∀ w : Fin n → ℕ, Function.Injective w →
      rankCount w (u.run w)=k ∧
      (u.trace w).length + (if w a < w (u.run w) then 1 else 0) ≤ b := by
  classical
  let C := deleteCut x false
  let P : Fin (n+1) → Fin (n+1) → Prop := fun i j => i=x.succAbove a ∧ j=x
  let Q : Fin n → Fin n → Prop := fun _ _ => False
  let z : Fin (n+1) → ℕ := fun i => if i=x then n+1 else i.val
  have hz : Function.Injective z := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    by_cases hix:i=x <;> by_cases hjx:j=x <;> simp [z,hix,hjx] at hij
    · exact hix.trans hjx.symm
    · omega
    · omega
    · exact Fin.ext hij
  have hzP : ∀i j,P i j→z i<z j := by
    intro i j hp
    obtain ⟨hi,hj⟩ := hp
    rw [hi,hj]
    have hne : x.succAbove a ≠ x := Fin.succAbove_ne x a
    simp only [z,hne,if_false,if_true]
    exact (x.succAbove a).isLt
  have hIdeal : ∀i j,P i j→j∈C.D→i∈C.D := by simp [C,deleteCut]
  have hFilter : ∀i j,P i j→i∈C.U→j∈C.U := by
    intro i j hp hi
    simp [P,C,deleteCut] at hp hi ⊢
    exact hp.2
  have hQ : ∀i j,P (C.embed i) (C.embed j)→Q i j := by
    intro i j hp
    exact False.elim (Fin.succAbove_ne x j hp.2)
  have hk0 : C.D.card ≤ k := by simp [C,deleteCut]
  have hk1 : k < C.D.card+n := by simpa [C,deleteCut] using hk
  let u := t.project C.keep fallback (C.fixed z)
  refine ⟨u,?_⟩
  intro w hw
  have hh := C.weighted_adversarial_projection P Q t z hz hzP hIdeal hFilter hQ
    k b hk0 hk1 fallback h w hw (by simp [Q])
  dsimp only at hh
  change rankCount w (u.run w)=k-C.D.card ∧
    (u.trace w).length +
      (lowerCharges P (C.extend z w) (C.embed (u.run w)) C.D).card +
      (upperCharges P (C.extend z w) (C.embed (u.run w)) C.U).card ≤ b at hh
  constructor
  · simpa [C,deleteCut] using hh.1
  · by_cases hlow : w a<w (u.run w)
    · have hV : C.extend z w (C.embed a)<C.extend z w (C.embed (u.run w)) :=
        (C.keep_order z w _ _ _ _ (C.ret a) (C.ret (u.run w))).mpr hlow
      have hx : x∈upperCharges P (C.extend z w) (C.embed (u.run w)) C.U := by
        simp only [upperCharges,Finset.mem_filter]
        refine ⟨by simp [C,deleteCut],?_⟩
        intro y hy
        have he : y=C.embed a := hy.1
        rw [he]
        exact hV
      have hPos := Finset.card_pos.mpr ⟨x,hx⟩
      simp only [hlow,if_true]
      have := hh.2
      omega
    · simp only [hlow,if_false]
      have := hh.2
      omega

/-- If the asymmetric one-unit budget is impossible for the smaller
problem, an ordinary algorithm with one more comparison is impossible
on one more key. This is only a conditional reduction. -/
theorem marked_budget_transfer {n k b : ℕ} (hn : 3≤n+1) (hk:k<n)
    (hHard : ∀ a : Fin n, ¬∃ u : Tree n, ∀ w:Fin n→ℕ, Function.Injective w →
      rankCount w (u.run w)=k ∧
      (u.trace w).length+(if w a<w (u.run w) then 1 else 0)≤b) :
    ¬∃ t : Tree (n+1), selectsWithin t (fun _ _ => False) k (b+1) := by
  classical
  have hNil : MatchingPrefix (fun _ _ : Fin (n+1) => False) 0 := MatchingPrefix.nil
  apply refutation_step (fun _ _ => False) k b (fun e => hNil.noLeaf hn k (b+1) e)
  intro x y hne _ _
  left
  rintro ⟨t,ht⟩
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq (x:=x) (y:=y) (hne)
  have hT : selectsWithin t (fun i j => i=y.succAbove a ∧ j=y) k b := by
    intro v hv hp
    apply ht v hv
    intro i j hij
    have hij' : i=x ∧ j=y := by simpa [leftBranch] using hij
    exact hp i j ⟨hij'.1.trans ha.symm,hij'.2⟩
  have h0 : 0<n := by omega
  let f : Fin n := ⟨0,h0⟩
  exact hHard a (marked_upper_deletion y a f k b hk t hT)

#print axioms marked_upper_deletion
#print axioms marked_budget_transfer
end SelectionProjection
