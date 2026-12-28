import Init
namespace AuthoritativeLookup
structure Claim where
  m : Nat
  k : Nat
def slotCheck (N : Nat) (atSlot : Nat → Claim) (m k i : Nat) : Bool :=
  decide (i < N) && decide (0 < m) && decide ((atSlot i).m=m) && decide (k ≤ (atSlot i).k)
def lookupCheck (N : Nat) (atSlot : Nat → Claim) (hashes : Nat → List Nat) (m k : Nat) : Bool :=
  (hashes m).any (slotCheck N atSlot m k)
theorem lookupCheck_sound {N : Nat} {atSlot : Nat → Claim} {hashes : Nat → List Nat}
    {m k : Nat} (h : lookupCheck N atSlot hashes m k=true) :
    ∃ i, i<N ∧ 0<m ∧ (atSlot i).m=m ∧ k≤(atSlot i).k := by
  unfold lookupCheck at h
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  simp only [slotCheck,Bool.and_eq_true,decide_eq_true_eq] at hi
  exact ⟨i,hi.1.1.1,hi.1.1.2,hi.1.2,hi.2⟩
def candidate (N : Nat) (atSlot : Nat → Claim) (m i : Nat) : Nat :=
  if i<N ∧ 0<m ∧ (atSlot i).m=m then (atSlot i).k else 0
def lookupBound (N : Nat) (atSlot : Nat → Claim) (hashes : Nat → List Nat) (m : Nat) : Nat :=
  ((hashes m).map (candidate N atSlot m)).foldr max 0
theorem foldr_max_sound (xs : List Nat) {k : Nat} (hk : 0<k) (h : k≤xs.foldr max 0) :
    ∃ x ∈ xs, k≤x := by
  induction xs with
  | nil => simp at h; omega
  | cons x xs ih =>
    simp only [List.foldr_cons] at h
    by_cases hx : k≤x
    · exact ⟨x,by simp,hx⟩
    · have ht : k≤xs.foldr max 0 := by omega
      obtain ⟨y,hy,hyk⟩ := ih ht
      exact ⟨y,by simp [hy],hyk⟩
theorem lookupBound_sound {N : Nat} {atSlot : Nat → Claim} {hashes : Nat → List Nat}
    {m k : Nat} (hk : 0<k) (h : k≤lookupBound N atSlot hashes m) :
    ∃ i, i<N ∧ 0<m ∧ (atSlot i).m=m ∧ k≤(atSlot i).k := by
  unfold lookupBound at h
  obtain ⟨x,hx,hxk⟩ := foldr_max_sound _ hk h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  unfold candidate at hxk
  split at hxk
  · rename_i hi
    exact ⟨i,hi.1,hi.2.1,hi.2.2,hxk⟩
  · omega
#print axioms lookupBound_sound
end AuthoritativeLookup
