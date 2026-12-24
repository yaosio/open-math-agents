import WeightedProjection
import MatchingRemoval
namespace SelectionProjection
open Finset

/-- Removing two specified keys as the highest keys leaves a natural
bijection with the n retained keys. -/
noncomputable def deleteTwoUpper {n : ℕ} (x : Fin (n+2)) (y : Fin (n+1)) : Cut (n+2) n where
  D := ∅
  U := {x,x.succAbove y}
  keep := fun i => (deleteKeep x i).bind (deleteKeep y)
  embed := fun j => x.succAbove (y.succAbove j)
  disjoint := by simp
  retained := by
    intro i
    cases hi : deleteKeep x i with
    | none =>
      have hix := (deleteKeep_none x i).mp hi
      simp [hix]
    | some a =>
      have ha:=deleteKeep_back x i a hi
      have hix:i≠x:=by rw [←ha];exact Fin.succAbove_ne x a
      have hay : i=x.succAbove y ↔ a=y := by
        rw [←ha]
        exact Fin.succAbove_right_injective.eq_iff
      simp [Option.bind,hi,hix,deleteKeep_none,hay]
  ret := by intro j;simp [deleteKeep_ret]
  back := by
    intro i j h
    cases hi:deleteKeep x i with
    | none => simp [hi] at h
    | some a =>
      have ha:=deleteKeep_back x i a hi
      have hb:=deleteKeep_back y a j (by simpa [hi] using h)
      simp [hb,ha]
  card := by
    have hne:x≠x.succAbove y := Ne.symm (Fin.succAbove_ne x y)
    simp [hne] <;> omega

/-- After two comparisons to different keys, put both compared-higher
keys at the top. Each retained predecessor below the answer forces an
extra comparison with its removed key, including a shared predecessor. -/
theorem Cut.upper_pair_budget {n m : ℕ} (C : Cut n m)
    (x y : Fin n) (a c fallback : Fin m) (hx : x∈C.U) (hy : y∈C.U)
    (hxy:x≠y) (hD:C.D=∅) (k b:ℕ) (hk:k<m) (t:Tree n)
    (h : selectsWithin t (fun i j=>(i=C.embed a∧j=x)∨(i=C.embed c∧j=y)) k b) :
    ∃ u : Tree m, ∀ w : Fin m→ℕ, Function.Injective w→
      rankCount w (u.run w)=k ∧
      (u.trace w).length+(if w a<w (u.run w) then 1 else 0)+
        (if w c<w (u.run w) then 1 else 0)≤b := by
  classical
  let P : Fin n→Fin n→Prop := fun i j=>(i=C.embed a∧j=x)∨(i=C.embed c∧j=y)
  let Q : Fin m→Fin m→Prop := fun _ _=>False
  let z:=C.extend (fun i=>i.val) (fun j=>j.val)
  have hz:Function.Injective z:=C.extend_injective (fun _ _ hh=>Fin.ext hh) (fun _ _ hh=>Fin.ext hh)
  have hzP:∀i j,P i j→z i<z j:=by
    intro i j hp
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C.keep_below_U _ _ (C.ret a) hx
    · exact C.keep_below_U _ _ (C.ret c) hy
  have hIdeal:∀i j,P i j→j∈C.D→i∈C.D:=by simp [hD]
  have hFilter:∀i j,P i j→i∈C.U→j∈C.U:=by
    intro i j hp hi
    rcases hp with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hx
    · exact hy
  have hQ:∀i j,P (C.embed i) (C.embed j)→Q i j:=by
    intro i j hp
    have hn: C.embed j∉C.U := (C.some_outside (C.ret j)).2
    rcases hp with ⟨_,he⟩|⟨_,he⟩
    · exact False.elim (hn (he.symm ▸ hx))
    · exact False.elim (hn (he.symm ▸ hy))
  have hk0:C.D.card≤k:=by simp [hD]
  have hk1:k<C.D.card+m:=by simpa [hD] using hk
  let u:=t.project C.keep fallback (C.fixed z)
  refine ⟨u,?_⟩
  intro w hw
  have hh:=C.weighted_adversarial_projection P Q t z hz hzP hIdeal hFilter hQ k b hk0 hk1 fallback h w hw (by simp [Q])
  dsimp only at hh
  change rankCount w (u.run w)=k-C.D.card ∧
    (u.trace w).length+(lowerCharges P (C.extend z w) (C.embed (u.run w)) C.D).card+
      (upperCharges P (C.extend z w) (C.embed (u.run w)) C.U).card≤b at hh
  constructor
  · simpa [hD] using hh.1
  · let Y:=upperCharges P (C.extend z w) (C.embed (u.run w)) C.U
    have hX : w a<w (u.run w)→x∈Y := by
      intro hlow
      have hV: C.extend z w (C.embed a)<C.extend z w (C.embed (u.run w)):=
        (C.keep_order z w _ _ _ _ (C.ret a) (C.ret (u.run w))).mpr hlow
      simp only [Y,upperCharges,Finset.mem_filter]
      refine ⟨hx,?_⟩
      intro j hj
      rcases hj with ⟨he,_⟩|⟨_,he⟩
      · rw [he];exact hV
      · exact False.elim (hxy he)
    have hY : w c<w (u.run w)→y∈Y := by
      intro hlow
      have hV: C.extend z w (C.embed c)<C.extend z w (C.embed (u.run w)):=
        (C.keep_order z w _ _ _ _ (C.ret c) (C.ret (u.run w))).mpr hlow
      simp only [Y,upperCharges,Finset.mem_filter]
      refine ⟨hy,?_⟩
      intro j hj
      rcases hj with ⟨_,he⟩|⟨he,_⟩
      · exact False.elim (hxy he.symm)
      · rw [he];exact hV
    have hCost:=hh.2
    change (u.trace w).length+(lowerCharges P (C.extend z w) (C.embed (u.run w)) C.D).card+Y.card≤b at hCost
    by_cases ha:w a<w (u.run w) <;> by_cases hc:w c<w (u.run w)
    · have hSub : {x,y}⊆Y := by
        intro j hj
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj
        rcases hj with rfl|rfl
        · exact hX ha
        · exact hY hc
      have hcard:=Finset.card_le_card hSub
      have hp : ({x,y}:Finset (Fin n)).card=2 := by simp [hxy]
      rw [hp] at hcard
      simp only [ha,hc,if_true]
      omega
    · have hcard:=Finset.card_pos.mpr ⟨x,hX ha⟩
      simp only [ha,hc,if_true,if_false];omega
    · have hcard:=Finset.card_pos.mpr ⟨y,hY hc⟩
      simp only [ha,hc,if_true,if_false];omega
    · simp only [ha,hc,if_false];omega

#print axioms deleteTwoUpper
#print axioms Cut.upper_pair_budget
end SelectionProjection
