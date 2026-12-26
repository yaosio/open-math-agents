import Lean

/-! Abstract arithmetic induction skeleton for the constructive order-two proof.
The hypotheses are precisely the ordinary construction lemmas in N2-PROOF.md,
not assumed in a final formal proof. -/
namespace N2Induction

theorem all_orders (Good EvenEnd : Nat → Prop)
    (seed : ∀ k, 6 ≤ k → k ≤ 11 → Good k)
    (oddExtend : ∀ m, 6 ≤ m → Good m → Good (2*m+1))
    (oddDouble : ∀ m, 6 ≤ m → m%2=1 → Good m → Good (2*m))
    (evenDouble : ∀ m, 6 ≤ m → Good m → EvenEnd m → Good (2*m))
    (evenFour : ∀ m, 6 ≤ m → m%4=0 → EvenEnd m)
    (evenSix : EvenEnd 6)
    (evenTen : EvenEnd 10)
    (evenFromOdd : ∀ u, 7 ≤ u → u%2=1 → Good u → EvenEnd (2*u)) :
    ∀ k, 6 ≤ k → Good k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hsmall : k ≤ 11
    · exact seed k hk hsmall
    · let m := k/2
      have hm : 6 ≤ m := by simp [m]; omega
      have hmk : m < k := by simp [m]; omega
      have hM := ih m hmk hm
      by_cases hkodd : k%2=1
      · have he : k=2*m+1 := by simp [m]; omega
        rw [he]
        exact oddExtend m hm hM
      · have he : k=2*m := by simp [m]; omega
        rw [he]
        by_cases hmod : m%2=1
        · exact oddDouble m hm hmod hM
        · apply evenDouble m hm hM
          by_cases hf : m%4=0
          · exact evenFour m hm hf
          · by_cases h6 : m=6
            · simpa [h6] using evenSix
            · by_cases h10 : m=10
              · simpa [h10] using evenTen
              · let u := m/2
                have hu : 7 ≤ u := by simp [u]; omega
                have huodd : u%2=1 := by simp [u]; omega
                have huk : u<k := by simp [u,m]; omega
                have heu : m=2*u := by simp [u]; omega
                have hU := ih u huk (by omega)
                rw [heu]
                exact evenFromOdd u hu huodd hU

end N2Induction

#print axioms N2Induction.all_orders
