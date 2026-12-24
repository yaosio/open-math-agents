import MinMaxOpening
import AdditionalProjection
namespace SelectionProjection

/-- General simple relation addition. The extra predecessor/successor
conditions are precisely what preserves old relations when exchanging
the two endpoints after an adverse comparison. -/
theorem simpleForce {n:ℕ} (P:Fin n→Fin n→Prop) (x y:Fin n) (hne:x≠y)
    (hPred:∀ z,P z x→P z y) (hSucc:∀ z,P y z→P x z):
    Forces (leftBranch P x y) P 1 := by
  classical
  have hA : Forces (leftBranch P x y) (leftBranch P x y) 0 :=
    Forces.leaf _ (Equiv.refl _) (fun v hv hp i j hij=>hp i j hij)
  have hB : Forces (leftBranch P x y) (leftBranch P y x) 0 := by
    refine Forces.leaf _ (Equiv.swap x y) ?_
    intro v hv hp i j hij
    have hvyx:=hp y x (Or.inr ⟨rfl,rfl⟩)
    have hP (a b:Fin n) (h:P a b):v a<v b:=hp a b (Or.inl h)
    rcases hij with hij|⟨rfl,rfl⟩
    · by_cases hix:i=x
      · subst i
        by_cases hjx:j=x
        · subst j;exact False.elim (lt_irrefl _ (hP x x hij))
        by_cases hjy:j=y
        · subst j;exact False.elim ((not_lt_of_ge hvyx.le) (hP x y hij))
        rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hjx hjy]
        exact hvyx.trans (hP x j hij)
      · by_cases hiy:i=y
        · subst i
          by_cases hjx:j=x
          · subst j
            exact False.elim (lt_irrefl _ (hP y y (hPred y hij)))
          by_cases hjy:j=y
          · subst j;exact False.elim (lt_irrefl _ (hP y y hij))
          rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hjx hjy]
          exact hP x j (hSucc j hij)
        · by_cases hjx:j=x
          · subst j
            rw [Equiv.swap_apply_of_ne_of_ne hix hiy,Equiv.swap_apply_left]
            exact hP i y (hPred i hij)
          · by_cases hjy:j=y
            · subst j
              rw [Equiv.swap_apply_of_ne_of_ne hix hiy,Equiv.swap_apply_right]
              exact (hP i y hij).trans hvyx
            · rw [Equiv.swap_apply_of_ne_of_ne hix hiy,Equiv.swap_apply_of_ne_of_ne hjx hjy]
              exact hP i j hij
    · rw [Equiv.swap_apply_left,Equiv.swap_apply_right]
      exact hvyx
  exact Forces.cmp P x y hne hA hB

theorem simpleForce_commutes {n:ℕ} (P:Fin n→Fin n→Prop) (x y u v:Fin n)
    (hne:x≠y) (hux:u≠x) (huy:u≠y) (hvx:v≠x) (hvy:v≠y)
    (hPred:∀ z,P z x→P z y) (hSucc:∀ z,P y z→P x z):
    Forces (leftBranch (leftBranch P x y) u v) (leftBranch P u v) 1 := by
  have hPred' : ∀z,leftBranch P u v z x→leftBranch P u v z y := by
    intro z h
    rcases h with h|⟨_,h⟩
    · exact Or.inl (hPred z h)
    · exact False.elim (hvx h.symm)
  have hSucc' : ∀z,leftBranch P u v y z→leftBranch P u v x z := by
    intro z h
    rcases h with h|⟨h,_⟩
    · exact Or.inl (hSucc z h)
    · exact False.elim (huy h.symm)
  have hf:=simpleForce (leftBranch P u v) x y hne hPred' hSucc'
  have hrel:leftBranch (leftBranch P u v) x y=leftBranch (leftBranch P x y) u v := by
    funext i j
    apply propext
    simp [leftBranch,or_assoc,or_comm,or_left_comm]
  rwa [hrel] at hf

/-- Refuted first moves transfer through a simple comparison on
disjoint endpoints. No recursive proof of the same child is presumed;
the excluded parent comparison is an explicit hypothesis. -/
theorem commute_failed_first {n:ℕ} (P:Fin n→Fin n→Prop) (x y u v:Fin n)
    (hne:x≠y) (huv:u≠v) (hux:u≠x) (huy:u≠y) (hvx:v≠x) (hvy:v≠y)
    (hPred:∀ z,P z x→P z y) (hSucc:∀ z,P y z→P x z) (k b:ℕ)
    (hNo:∀l r:Tree n,¬selectsWithin (.cmp u v l r) P k (b+2)):
    ∀ l r:Tree n,¬selectsWithin (.cmp u v l r) (leftBranch P x y) k (b+1) := by
  intro l r h
  have hc := selectsWithin_children (leftBranch P x y) u v l r k (b+1) h
  have hl : selectsWithin l (leftBranch (leftBranch P x y) u v) k b := by
    exact hc.1
  have hr : selectsWithin r (leftBranch (leftBranch P x y) v u) k b := by
    exact hc.2
  obtain ⟨l',hl'⟩:=(simpleForce_commutes P x y u v hne hux huy hvx hvy hPred hSucc).transport l hl
  obtain ⟨r',hr'⟩:=(simpleForce_commutes P x y v u hne hvx hvy hux huy hPred hSucc).transport r hr
  exact hNo l' r' (by simpa [Nat.add_assoc] using selectsWithin_join P u v huv l' r' k (b+1) hl' hr')

#print axioms simpleForce
#print axioms commute_failed_first
end SelectionProjection
