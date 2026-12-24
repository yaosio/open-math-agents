import IntervalInjection
namespace LB
open Finset
variable {α:Type*} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 200000000
set_option linter.unusedSectionVars false

theorem intervalSolved_middle {P:SPO α} {k:ℕ} {e:α} {t:IntervalToken α}
    (hi:1≤k) (hk:k≤Fintype.card α) (hs:Solved P k e)
    (ht:IntervalValid P k t):
    t.1 e=1 := by
  classical
  let D:Finset α:=univ.filter fun u=>P.lt u e
  have hD:D.card=k-1:=hs.2
  have hne:e∉D:=by simp [D,P.irrefl]
  have hL:=ht.2.1
  have hU:=ht.2.2.1
  have hg:=ht.1
  by_contra he
  have hside:t.1 e=0∨t.1 e=2:=by omega
  rcases hside with h0|h2
  · have hsub:insert e D⊆intervalSet t.1 0:=by
      intro u hu
      rw [Finset.mem_insert] at hu
      apply mem_intervalSet.mpr
      rcases hu with rfl|hu
      · exact h0
      · have hp:P.lt u e:=by simpa [D]using hu
        have hh:=(hg u e hp).1
        rw [h0] at hh
        omega
    have hc:=Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hne,hD] at hc
    omega
  · have hsub:Dᶜ⊆intervalSet t.1 2:=by
      intro u hu
      apply mem_intervalSet.mpr
      by_cases h:u=e
      · simpa [h] using h2
      · rcases hs.1 u h with hp|hp
        · exfalso
          exact (Finset.mem_compl.mp hu) (by simp [D,hp])
        · have hh:=(hg e u hp).1
          rw [h2] at hh
          omega
    have hc:=Finset.card_le_card hsub
    rw [Finset.card_compl,hD] at hc
    omega

theorem intervalSolved_shape {P:SPO α} {k:ℕ} {e:α} {t:IntervalToken α}
    (hi:1≤k) (hk:k≤Fintype.card α) (hs:Solved P k e)
    (ht:IntervalValid P k t):
    t.2=[] ∧ (∀ u,t.1 u=1 ↔ u=e) ∧
    (∀ u,P.lt u e→t.1 u=0) ∧ (∀ u,P.lt e u→t.1 u=2) := by
  have he:=intervalSolved_middle hi hk hs ht
  have hg:=ht.1
  have hb (u:α) (hu:P.lt u e):t.1 u=0:=by
    obtain ⟨h1,h2⟩:=hg u e hu
    rw [he] at h1 h2
    omega
  have ha (u:α) (hu:P.lt e u):t.1 u=2:=by
    obtain ⟨h1,h2⟩:=hg e u hu
    rw [he] at h1 h2
    omega
  have hM (u:α):t.1 u=1 ↔ u=e:=by
    constructor
    · intro hu
      by_contra hn
      rcases hs.1 u hn with hp|hp
      · have hh:=hb u hp
        omega
      · have hh:=ha u hp
        omega
    · intro hu
      rw [hu,he]
  have hset:intervalSet t.1 1={e}:=by
    ext u
    simp [mem_intervalSet,hM]
  have hc:=ht.2.2.2.1
  rw [hset,Finset.card_singleton] at hc
  have hzero:t.2.length=0:=by omega
  exact ⟨List.length_eq_zero_iff.mp hzero,hM,hb,ha⟩

theorem intervalTokens_solved_le_one {P:SPO α} {k:ℕ} {e:α}
    (hi:1≤k) (hk:k≤Fintype.card α) (hs:Solved P k e):
    (intervalTokens P k).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro t ht u hu
  obtain ⟨htw,htm,htb,hta⟩:=intervalSolved_shape hi hk hs (mem_intervalTokens.mp ht)
  obtain ⟨huw,hum,hub,hua⟩:=intervalSolved_shape hi hk hs (mem_intervalTokens.mp hu)
  apply Prod.ext
  · funext z
    by_cases hz:z=e
    · exact (htm z).mpr hz |>.trans ((hum z).mpr hz).symm
    · rcases hs.1 z hz with h|h
      · exact (htb z h).trans (hub z h).symm
      · exact (hta z h).trans (hua z h).symm
  · exact htw.trans huw.symm

theorem intervalTokens_le_leaves (P:SPO α) {k:ℕ} (hi:1≤k) (hk:k≤Fintype.card α)
    (T:CTree α) (hT:Correct P k T):
    (intervalTokens P k).card≤T.leaves := by
  induction T generalizing P with
  | leaf e=>exact intervalTokens_solved_le_one hi hk (solved_of_correct_leaf hT)
  | node x y a b ha hb=>
    simp only [CTree.leaves]
    by_cases hxy:P.lt x y
    · have h:=ha P (correct_lt_of_lt hT hxy);omega
    · by_cases hyx:P.le y x
      · have h:=hb P (correct_ge_of_le hT hyx);omega
      · have hne:x≠y:=fun h=>hyx (Or.inl h.symm)
        have hxy':¬P.le x y:=not_le_of_incomp hne.symm hxy
        have h1:=ha (P.add x y) (correct_add_left hT hyx)
        have h2:=hb (P.add y x) (correct_add_right hT hxy')
        have h:=intervalTokens_subadd P k x y hne hyx hxy'
        omega

theorem intervalTokens_le_two_pow_of_cost (P : SPO α) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ Fintype.card α)
    (T : CTree α) (hT : Correct P i T) (d : ℕ)
    (hd : ∀ f, IsLinExt P f → T.pathLen f ≤ d) : (intervalTokens P i).card ≤ 2 ^ d := by
  induction T generalizing P d with
  | leaf e =>
    exact (intervalTokens_solved_le_one hi hin (solved_of_correct_leaf hT)).trans Nat.one_le_two_pow
  | node x y t₁ t₂ ih₁ ih₂ =>
    -- some consistent input exists and makes at least one comparison, so `d ≥ 1`
    obtain ⟨f₀, hf₀⟩ := exists_linExt P
    have hd0 := hd f₀ hf₀
    simp only [CTree.pathLen] at hd0
    have hd1 : 1 ≤ d := by omega
    have hpow : (2 : ℕ) ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
      rw [← two_mul, ← pow_succ']; congr 1; omega
    by_cases hxy : P.lt x y
    · have := ih₁ P (correct_lt_of_lt hT hxy) (d - 1) fun f hf => by
        have := hd f hf
        simp only [CTree.pathLen, if_pos (hf.2 x y hxy)] at this
        omega
      omega
    · by_cases hyx : P.le y x
      · have := ih₂ P (correct_ge_of_le hT hyx) (d - 1) fun f hf => by
          have := hd f hf
          have hn : ¬ f x < f y := by
            rcases hyx with rfl | hyx
            · exact lt_irrefl _
            · have := hf.2 y x hyx; omega
          simp only [CTree.pathLen, if_neg hn] at this
          omega
        omega
      · have hne : x ≠ y := fun h => hyx (Or.inl h.symm)
        have hyx' : ¬ P.lt y x := fun h => hyx (Or.inr h)
        have hxy' : ¬ P.le x y := not_le_of_incomp hne.symm hxy
        have e₁ := ih₁ (P.add x y) (correct_add_left hT hyx) (d - 1) fun f hf => by
          have := hd f hf.of_add
          simp only [CTree.pathLen, if_pos (hf.lt_of_add hyx)] at this
          omega
        have e₂ := ih₂ (P.add y x) (correct_add_right hT hxy') (d - 1) fun f hf => by
          have := hd f hf.of_add
          have hn : ¬ f x < f y := by have := hf.lt_of_add hxy'; omega
          simp only [CTree.pathLen, if_neg hn] at this
          omega
        have := intervalTokens_subadd P i x y hne hyx hxy'
        omega


#print axioms intervalTokens_le_leaves
#print axioms intervalTokens_le_two_pow_of_cost
end LB
