import SmallWords

namespace TernarySmall
open N2Block SmallWords

def arr3 : List (Fin 3) := [0,0,0,1,2,2,1,0,1,0,2,0,2,1,2,1,1,0,0,2,2,2,0,1,1,1,2]
def w3 (i:Nat):Fin 3:=arr3.getD (i%27) 0
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem inj : ∀ i j:Fin 27, (w3 i.val=w3 j.val) → (w3 (i.val+1)=w3 (j.val+1)) →
    (w3 (i.val+2)=w3 (j.val+2)) → i=j := by decide

theorem occ_check : ∀ s:Fin 27,∀ L:Fin 28,∀ a b:Fin 3,
    occ w3 a s.val L.val≤occ w3 b s.val L.val+3 := by decide

theorem mod_eq (i j:Nat) (h:i%27=j%27) : w3 i=w3 j := by simp [w3,h]

theorem three : IsDeBruijn 3 3 w3 ∧ ∀ s L (a b:Fin 3), L≤3^3 → occ w3 a s L≤occ w3 b s L+3 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    exact mod_eq _ _ (Nat.add_mod_right i 27)
  · intro i j hi hj H
    exact congrArg Fin.val (inj ⟨i,hi⟩ ⟨j,hj⟩ (H 0 (by decide)) (H 1 (by decide)) (H 2 (by decide)))
  · intro s L a b hL
    rw [occ_start_mod w3 mod_eq a s L,occ_start_mod w3 mod_eq b s L]
    exact occ_check ⟨s%27,Nat.mod_lt _ (by decide)⟩ ⟨L,by omega⟩ a b
end TernarySmall
#print axioms TernarySmall.three
