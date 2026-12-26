import Mathlib.Tactic
namespace ForcedReservoir

/-- Periodic odd-cycle pair equalities force uniform buffer. -/
theorem odd_pair_eq (z : Nat → Int) (k : Nat)
    (hk : Odd k) (hp : ∀ i, z (i+k)=z i)
    (h : ∀ i,z i+z (i+1)=2) : ∀ i,z i=1 := by
  obtain ⟨t,rfl⟩ := hk
  intro i
  have step (j : Nat) : z (i+2*j)=z i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have a := h (i+2*j)
      have b := h (i+2*j+1)
      have c : i+2*(j+1)=i+2*j+1+1 := by omega
      rw [c]
      omega
  have a := h (i+2*t)
  have b := step t
  have c := hp i
  rw [show i+(2*t+1)=i+2*t+1 by omega] at c
  omega

/-- If every adjacent pair is at least 2 and the total buffer mass is k,
    then all pair bounds are tight. -/
theorem pair_lower_tight (z : Nat → Int) (k : Nat)
    (hk : 0<k) (hp : ∀ i,z (i+k)=z i)
    (total : ∑ i ∈ Finset.range k,z i = k)
    (h : ∀ i,2≤z i+z (i+1)) : ∀ i<k,z i+z (i+1)=2 := by
  have shift (m : Nat) : (∑ i ∈ Finset.range m,z (i+1)) + z 0 =
      (∑ i ∈ Finset.range m,z i) + z m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      omega
  have per : z k=z 0 := by simpa using hp 0
  have s := shift k
  have tsum : (∑ i ∈ Finset.range k,(z i+z (i+1)-2))=0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    norm_num at *
    omega
  intro i hi
  have H : ∀ a ∈ Finset.range k,0≤z a+z (a+1)-2 := by
    intro a _
    linarith [h a]
  have J : z i+z (i+1)-2≤∑ a ∈ Finset.range k,(z a+z (a+1)-2) :=
    Finset.single_le_sum H (Finset.mem_range.mpr hi)
  rw [tsum] at J
  linarith [h i]

theorem uniform (z : Nat → Int) (k : Nat)
    (hk : Odd k) (hp : ∀ i,z (i+k)=z i)
    (total : ∑ i ∈ Finset.range k,z i = k)
    (h : ∀ i,2≤z i+z (i+1)) : ∀ i,z i=1 := by
  have hk0 : 0<k := by obtain ⟨t,ht⟩:=hk;omega
  have periodic (i : Nat) : z i=z (i%k) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases H : i<k
      · rw [Nat.mod_eq_of_lt H]
      · have q : i - k < i :=  by omega
        have e : i - k + k = i := by omega
        have a := hp (i-k)
        rw [e] at a
        rw [a,ih (i-k) q]
        rw [Nat.mod_eq_sub_mod (by omega : k ≤ i)]
  apply odd_pair_eq z k hk hp
  intro i
  have a := pair_lower_tight z k hk0 hp total h (i%k) (Nat.mod_lt _ hk0)
  have p : ((i % k)+1)%k=(i+1)%k := by rw [Nat.add_mod, Nat.mod_mod]; rw [←Nat.add_mod]
  have p1 : z (i+1)=z ((i%k)+1) := by
    calc
      z (i+1)=z ((i+1)%k) := periodic _
      _=z (((i%k)+1)%k) := by rw [p]
      _=z (i%k+1) := (periodic _).symm
  calc
    z i+z (i+1)=z (i%k)+z (i%k+1) := by rw [p1,←periodic i]
    _=2 := a
end ForcedReservoir
#print axioms ForcedReservoir.odd_pair_eq
#print axioms ForcedReservoir.pair_lower_tight
#print axioms ForcedReservoir.uniform
