import N2Block
namespace SmallWords
open N2Block

def w2 (i:Nat):Fin 2 := if i%4<2 then 0 else 1
def arr5 : List (Fin 5) := [0,4,4,2,3,1,1,0,2,4,3,3,2,0,1,4,0,3,4,1,2,2,1,3,0]
def w5 (i:Nat):Fin 5 := arr5.getD (i%25) 0

theorem occ_start_mod {k p:Nat} (w:Nat→Fin k) (h:∀ i j, i%p=j%p→w i=w j)
    (a:Fin k) (s L:Nat) : occ w a s L=occ w a (s%p) L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [occ_succ,occ_succ,ih]
    have H : w (s+L)=w (s%p+L) := h _ _ (Nat.mod_add_mod s p L).symm
    rw [H]

theorem finite_cert {k:Nat} (hk:0<k) (w:Nat→Fin k)
    (hmod:∀ i j, i%(k^2)=j%(k^2)→w i=w j)
    (hinj:∀ i j:Fin (k^2), w i.val=w j.val → w (i.val+1)=w (j.val+1) → i=j)
    (hocc:∀ s:Fin (k^2),∀ L:Fin (k^2+1),∀ a b:Fin k,
      occ w a s.val L.val≤occ w b s.val L.val+2) :
    IsDeBruijn 2 k w ∧ ∀ s L (a b:Fin k), L≤k^2→occ w a s L≤occ w b s L+2 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    exact hmod _ _ (Nat.add_mod_right i (k^2))
  · intro i j hi hj H
    exact congrArg Fin.val (hinj ⟨i,hi⟩ ⟨j,hj⟩ (H 0 (by decide)) (H 1 (by decide)))
  · intro s L a b hL
    rw [occ_start_mod w hmod a s L,occ_start_mod w hmod b s L]
    have hp : 0<k^2 := Nat.pow_pos hk
    exact hocc ⟨s%(k^2),Nat.mod_lt _ hp⟩ ⟨L,by omega⟩ a b

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem two : IsDeBruijn 2 2 w2 ∧ ∀ s L (a b:Fin 2), L≤2^2→occ w2 a s L≤occ w2 b s L+2 := by
  apply finite_cert (by decide)
  · intro i j h
    unfold w2
    change i%4=j%4 at h
    rw [h]
  · decide
  · decide

theorem five : IsDeBruijn 2 5 w5 ∧ ∀ s L (a b:Fin 5), L≤5^2→occ w5 a s L≤occ w5 b s L+2 := by
  apply finite_cert (by decide)
  · intro i j h
    unfold w5
    change i%25=j%25 at h
    rw [h]
  · decide
  · decide

end SmallWords

#print axioms SmallWords.two
#print axioms SmallWords.five
