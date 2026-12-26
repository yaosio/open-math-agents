import N2Conditional
namespace N2Unconditional
open N2Assembly OddExtension CycleEndpoint

theorem odd_good : ∀ k, 7≤k → k%2=1 → Good k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk ho
    by_cases hs:k≤11
    · exact seed k (by omega) hs
    · let m:=k/2
      have hm:6≤m:=by simp [m]; omega
      have HE:k=2*m+1:=by simp [m]; omega
      have hm' : m<k:=by simp [m]; omega
      by_cases hmo:m%2=1
      · obtain ⟨_,P,_⟩:=ih m hm' (by omega) hmo
        rw [HE]
        exact ⟨by omega,odd_extend m (by omega) P⟩
      · let P:=ZigzagSystem.build m (by omega) (by omega)
        rw [HE]
        exact ⟨by omega,odd_extend m (by omega) P⟩

theorem twice_odd_good (m:Nat) (hm:3≤m) (ho:m%2=1) : Good (2*m) := by
  by_cases h3:m=3
  · subst m
    exact seed 6 (by decide) (by decide)
  · by_cases h5:m=5
    · subst m
      exact seed 10 (by decide) (by decide)
    · obtain ⟨_,P,h⟩:=odd_good m (by omega) ho
      exact ⟨by omega,odd_double (by omega) ho P h⟩

-- All allowed alphabet sizes not divisible by four are settled unconditionally.
theorem orderTwo_odd_or_twice_odd :
    ∀ k, 2≤k → k≠3 → k%4≠0 →
      ∃ w:Nat→Fin k, N2Block.IsDeBruijn 2 k w ∧
      ∀ s L (a b:Fin k), L≤k^2 → N2Block.occ w a s L ≤ N2Block.occ w b s L+2 := by
  intro k hk h3 h4
  by_cases h2:k=2
  · subst k; exact ⟨SmallWords.w2,SmallWords.two⟩
  · by_cases h5:k=5
    · subst k; exact ⟨SmallWords.w5,SmallWords.five⟩
    · by_cases ho:k%2=1
      · obtain ⟨h,P,hP⟩:=odd_good k (by omega) ho
        exact SystemBridge.cyclic_to_debruijn h P hP
      · let m:=k/2
        have he:k=2*m:=by simp [m];omega
        have hm:3≤m:=by simp [m];omega
        have ho:m%2=1:=by simp [m];omega
        obtain ⟨h,P,hP⟩:=twice_odd_good m hm ho
        rw [he]
        exact SystemBridge.cyclic_to_debruijn h P hP

end N2Unconditional
#print axioms N2Unconditional.orderTwo_odd_or_twice_odd
