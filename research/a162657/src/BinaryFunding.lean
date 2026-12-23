import CrossFundedFlip

namespace BinaryFunding
open Phase19 ChargeArithmetic PeriodicAdjoin BothParities ChargePeriods

theorem tower_next (r i : ℕ) :
    G r (2^(i+1))=G r (2^i)*(r^(2^i)+1) := by
  rw [pow_succ,G_times]
  simp [G,Finset.sum_range_succ,Nat.add_comm]

theorem at_most_one_layer {p r i j : ℕ} (hp : p.Prime) (hn : p≠2) (hij : i<j)
    (h : p∣r^(2^i)+1) : ¬p∣r^(2^j)+1 := by
  have hpOne := hp.one_lt
  have hpTwo : 2<p := by omega
  have h₀ : r^(2^i)%p=p-1 := mod_minus_one_of_dvd_succ (by omega) h
  have h₁ : r^(2^(i+1))%p=1 := by
    rw [pow_succ,pow_mul,Nat.pow_mod,h₀,pow_two]
    exact qmul_minus_one p (by omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
  have h₂ : r^(2^j)%p=1 := by
    rw [hk,pow_add]
    exact return_mul hp h₁ _
  intro hd
  have ht := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod,h₂,Nat.mod_eq_of_lt hp.one_lt,Nat.mod_eq_of_lt hpTwo] at ht
  omega

/-- For each fixed odd destination the charge stabilizes permanently,
even while binary funding below can grow without bound. -/
theorem odd_charge_stabilizes {p r : ℕ} (hp : p.Prime) (hn : p≠2) :
    ∃ E : ℕ, ∀ k : ℕ, v p (G r (2^(E+k)))=v p (G r (2^E)) := by
  have hStep (i : ℕ) (h : ¬p∣r^(2^i)+1) :
      v p (G r (2^(i+1)))=v p (G r (2^i)) := by
    have hPos : 0<G r (2^i) := Gpos _ _ (pow_pos (by decide) _)
    have hv : v p (r^(2^i)+1)=0 := Nat.factorization_eq_zero_of_not_dvd h
    rw [tower_next,v_mul hPos (by omega),hv,add_zero]
  by_cases h : ∃ i : ℕ, p∣r^(2^i)+1
  · obtain ⟨i,hi⟩ := h
    refine ⟨i+1,fun k => ?_⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have hnD := at_most_one_layer hp hn (i:=i) (j:=i+1+k) (by omega) hi
      rw [show i+1+(k+1)=i+1+k+1 by omega,hStep _ hnD,ih]
  · refine ⟨0,fun k => ?_⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      have hnD : ¬p∣r^(2^(0+k))+1 := fun hd => h ⟨0+k,hd⟩
      rw [show 0+(k+1)=0+k+1 by omega,hStep _ hnD,ih]

theorem exact_binary_reservoir {r : ℕ} (hr : r.Prime) (hc : (2:ℕ).Coprime r) (i : ℕ) :
    v 2 (G r (2^(i+1)))=v 2 (r+1)+i := by
  induction i with
  | zero =>
    have h2 : G r 2=r+1 := by simp [G,Finset.sum_range_succ,Nat.add_comm]
    simp [h2]
  | succ i ih =>
    have hn : ¬2∣r := Nat.prime_two.coprime_iff_not_dvd.mp hc
    have hR : r%2=1 := by
      have hLt : r%2<2 := Nat.mod_lt _ (by decide)
      have hneq : r%2≠0 := fun h=>hn (Nat.dvd_of_mod_eq_zero h)
      omega
    have hOne : r^(2^(i+1))%2=1 := by rw [Nat.pow_mod,hR,one_pow]; decide
    have hE : Even (2^(i+1):ℕ) := even_iff_two_dvd.mpr (by rw [pow_succ]; exact dvd_mul_left _ _)
    have h := G_lift_charge_p Nat.prime_two hr (pow_pos (by decide) _) hc hOne hE
    change v 2 (G r (2^(i+1)*2))=v 2 (G r (2^(i+1)))+1 at h
    rw [pow_succ,h,ih,Nat.add_assoc]

#print axioms odd_charge_stabilizes
#print axioms exact_binary_reservoir

/-- A single period, independent of the binary funding budget, thickens
every donor length into an entire progression with unchanged charges. -/
theorem thicken_donor {r A D : ℕ} (hA : 0<A) (hc : r.Coprime D)
    (k p : ℕ) (hp : p.Prime) (hD : p∣D) :
    v p (G r (A*(1+D.totient*D*k)))=v p (G r A) := by
  let T := D.totient*D
  have hF : p∣G (r^A) (T*k) :=
    hD.trans (period_funding (geom_return (hc.pow_left A)))
  have hn : ¬p∣G (r^A) (1+T*k) := by
    rw [Gadd]
    intro hd
    have hh := Nat.dvd_sub hd (dvd_mul_of_dvd_right hF ((r^A)^1))
    rw [Nat.add_sub_cancel] at hh
    exact hp.not_dvd_one (by simpa [G] using hh)
  change v p (G r (A*(1+T*k)))=_
  rw [G_times,v_mul (Gpos _ _ hA) (Gpos _ _ (by omega))]
  have h0 : v p (G (r^A) (1+T*k))=0 := Nat.factorization_eq_zero_of_not_dvd hn
  rw [h0,add_zero]

#print axioms thicken_donor
end BinaryFunding
