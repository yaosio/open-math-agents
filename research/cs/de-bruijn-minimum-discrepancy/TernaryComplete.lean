import TernaryBoundaryTable
import TernarySmall

namespace TernaryComplete
open N2Block
theorem H3 : ∀ n:Nat,3 ≤ n →
  ∃ w:Nat→Fin 3, IsDeBruijn n 3 w ∧ ∀ s L (a b:Fin 3), L≤3^n → occ w a s L≤occ w b s L+n := by
  intro n hn
  by_cases h:n=3
  · subst n
    exact ⟨TernarySmall.w3,TernarySmall.three⟩
  · have H:3≤n-1:=by omega
    have E:=TernaryFinal.theorem_of_core (TernaryCore.spec (n-1) H
      (TernaryBoundary.boundary_of_certificate H (TernaryBoundaryTable.certificate H)))
    rw [show n-1+1=n by omega] at E
    obtain ⟨w,hw,hb⟩:=E
    refine ⟨w,hw,?_⟩
    intro s L a b hL
    have J:=hb s L a b hL
    omega
end TernaryComplete
#print axioms TernaryComplete.H3
