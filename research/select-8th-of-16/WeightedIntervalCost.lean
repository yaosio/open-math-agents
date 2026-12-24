import WeightedInterval
namespace LB
open Finset
variable {α:Type*} [Fintype α] [DecidableEq α]
set_option maxHeartbeats 200000000
set_option linter.unusedSectionVars false

open Classical in
theorem intervalSolved_lower_eq {P:SPO α} {k:ℕ} {e:α} {t:IntervalToken α}
    (hi:1≤k) (hk:k≤Fintype.card α) (hs:Solved P k e)
    (ht:IntervalValid P k t):
    intervalSet t.1 0=univ.filter (fun z=>P.lt z e) := by
  classical
  obtain ⟨_,hm,hb,ha⟩:=intervalSolved_shape hi hk hs ht
  ext z
  simp only [mem_intervalSet,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hz
    have hne:z≠e:=by
      intro he
      have hh:=(hm z).mpr he
      omega
    rcases hs.1 z hne with hp|hp
    · exact hp
    · have hh:=ha z hp
      omega
  · exact hb z

noncomputable def belowPenalty (w:α→ℕ) (f:α→ℕ) (e:α):ℕ :=
  ∑ z∈univ.filter (fun z=>f z<f e),w z

theorem weightedIntervalTokens_solved_bound {P:SPO α} {k:ℕ} {e:α}
    (hi:1≤k) (hk:k≤Fintype.card α) (hs:Solved P k e) (w:α→ℕ)
    {f:α→ℕ} (hf:IsLinExt P f):
    (weightedIntervalTokens P k w).card≤2^(belowPenalty w f e) := by
  classical
  have hD:(univ.filter fun z=>P.lt z e)=(univ.filter fun z=>f z<f e) := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · exact hf.2 z e
    · intro h
      have hne:z≠e:=fun he=>by simp [he] at h
      rcases hs.1 z hne with hp|hp
      · exact hp
      · have hh:=hf.2 e z hp;omega
  rw [←Finset.card_range (2^(belowPenalty w f e))]
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro t ht
    obtain ⟨ht,ha⟩:=mem_weightedIntervalTokens.mp ht
    have hL:=intervalSolved_lower_eq hi hk hs (mem_intervalTokens.mp ht)
    unfold intervalPenalty at ha
    rw [hL,hD] at ha
    exact Finset.mem_range.mpr ha
  · intro t ht v hv he
    apply Prod.ext
    · exact Finset.card_le_one.mp (intervalTokens_solved_le_one hi hk hs) t.1
        (mem_weightedIntervalTokens.mp ht).1 v.1 (mem_weightedIntervalTokens.mp hv).1
    · exact he

theorem weightedIntervalTokens_le_two_pow_of_cost (P:SPO α) {k:ℕ}
    (hi:1≤k) (hk:k≤Fintype.card α) (w:α→ℕ)
    (T:CTree α) (hT:Correct P k T) (d:ℕ)
    (hd:∀ f, IsLinExt P f→T.pathLen f+belowPenalty w f (T.eval f)≤d):
    (weightedIntervalTokens P k w).card≤2^d := by
  induction T generalizing P d with
  | leaf e=>
    obtain ⟨f,hf⟩:=exists_linExt P
    have hh:=hd f hf
    simp [CTree.pathLen,CTree.eval] at hh
    exact (weightedIntervalTokens_solved_bound hi hk (solved_of_correct_leaf hT) w hf).trans
      (Nat.pow_le_pow_right (by decide) hh)
  | node x y a b ha hb=>
    obtain ⟨f₀,hf₀⟩:=exists_linExt P
    have hh:=hd f₀ hf₀
    simp only [CTree.pathLen] at hh
    have hd1:1≤d:=by omega
    have hpow:(2:ℕ)^d=2^(d-1)+2^(d-1):=by rw [←two_mul,←pow_succ'];congr 1;omega
    by_cases hxy:P.lt x y
    · have h:=ha P (correct_lt_of_lt hT hxy) (d-1) fun f hf=>by
        have hh:=hd f hf
        simp only [CTree.pathLen,CTree.eval,if_pos (hf.2 x y hxy)] at hh
        omega
      omega
    · by_cases hyx:P.le y x
      · have h:=hb P (correct_ge_of_le hT hyx) (d-1) fun f hf=>by
          have hh:=hd f hf
          have hn:¬f x<f y:=by
            rcases hyx with rfl|hlt
            · exact lt_irrefl _
            · exact not_lt_of_ge (Nat.le_of_lt (hf.2 y x hlt))
          simp only [CTree.pathLen,CTree.eval,if_neg hn] at hh
          omega
        omega
      · have hne:x≠y:=fun h=>hyx (Or.inl h.symm)
        have hxy':¬P.le x y:=not_le_of_incomp hne.symm hxy
        have h1:=ha (P.add x y) (correct_add_left hT hyx) (d-1) fun f hf=>by
          have hh:=hd f hf.of_add
          simp only [CTree.pathLen,CTree.eval,if_pos (hf.lt_of_add hyx)] at hh
          omega
        have h2:=hb (P.add y x) (correct_add_right hT hxy') (d-1) fun f hf=>by
          have hh:=hd f hf.of_add
          have hn:¬f x<f y:=not_lt_of_ge (Nat.le_of_lt (hf.lt_of_add hxy'))
          simp only [CTree.pathLen,CTree.eval,if_neg hn] at hh
          omega
        have h:=weightedIntervalTokens_subadd P k w x y hne hyx hxy'
        omega

#print axioms weightedIntervalTokens_le_two_pow_of_cost
end LB
