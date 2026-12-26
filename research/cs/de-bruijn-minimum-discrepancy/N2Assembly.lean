import N2Induction
import OddExtension
import Compatible

namespace N2Assembly
open SystemBridge PathDouble CycleEndpoint Compatible OddExtension

def Good (m:Nat) : Prop := ∃ hm : 1<m, ∃ P:System (Fin m), Cyclic m hm P.finish

def Comp (m:Nat) : Prop := ∃ hm:1<m, IsCompatible m hm

theorem seed (k:Nat) (hlo:6≤k) (hhi:k≤11) : Good k := by
  by_cases h:k=6
  · subst k; exact ⟨by decide,SeedsSystem.sys6,SeedsSystem.seed6_cyclic⟩
  · by_cases h7:k=7
    · subst k; exact ⟨by decide,SeedsSystem.sys7,SeedsSystem.seed7_cyclic⟩
    · by_cases h8:k=8
      · subst k; exact ⟨by decide,SeedsSystem.sys8,SeedsSystem.seed8_cyclic⟩
      · by_cases h9:k=9
        · subst k; exact ⟨by decide,SeedsSystem.sys9,SeedsSystem.seed9_cyclic⟩
        · by_cases h10:k=10
          · subst k; exact ⟨by decide,SeedsSystem.sys10,SeedsSystem.seed10_cyclic⟩
          · have h11:k=11:=by omega
            subst k; exact ⟨by decide,SeedsSystem.sys11,SeedsSystem.seed11_cyclic⟩

-- The only remaining infinite input: compatibility at twice an odd order ≥7.
theorem all_good (remaining : ∀ u, 7≤u → u%2=1 → Good u → Comp (2*u)) :
    ∀ k, 6≤k → Good k := by
  apply N2Induction.all_orders Good Comp seed
  · intro m hm h
    obtain ⟨_,P,hP⟩:=h
    exact ⟨by omega,odd_extend m (by omega) P⟩
  · intro m hm ho h
    obtain ⟨_,P,hP⟩:=h
    exact ⟨by omega,odd_double (by omega) ho P hP⟩
  · intro m hm h he
    obtain ⟨_,P,hP⟩:=h
    obtain ⟨_,hC⟩:=he
    exact ⟨by omega,double_compatible (by omega) P hP hC⟩
  · intro m hm he
    exact ⟨by omega,compatible_four (by omega) he⟩
  · exact ⟨by decide,compatible6⟩
  · exact ⟨by decide,compatible10⟩
  · exact remaining

theorem all_n2_large (remaining : ∀ u, 7≤u → u%2=1 → Good u → Comp (2*u)) :
    ∀ k, 6≤k → ∃ w:Nat→Fin k, N2Block.IsDeBruijn 2 k w ∧
      ∀ s L (a b:Fin k), L≤k^2 → N2Block.occ w a s L≤N2Block.occ w b s L+2 := by
  intro k hk
  obtain ⟨h,P,hP⟩:=all_good remaining k hk
  exact cyclic_to_debruijn h P hP

end N2Assembly
#print axioms N2Assembly.all_n2_large
