import RootThree
import AntichainTransfer
namespace SelectionProjection.Certificate.General

def base16 : PackedClaim := ⟨16,7,27,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩

/-- The previously known unrestricted sixteen-key lower bound follows
from the fourteen-key median lower bound, without another search. -/
theorem base16_of_base14 (h : base14.Sound) : base16.Sound := by
  have h15 := a4_of_base14 h
  have hl : ¬ ∃ t : Tree 15, selectsWithin t (fun _ _=>False) 7 26 := by
    apply noSelection_weaken (Q:=rel (decode a4.n a4.rows)) (fun _ _ h=>h.elim)
    exact h15
  have hh := antichain_add_max (n:=15) (k:=7) (b:=26) (by decide) hl
  apply noSelection_weaken (Q:=fun _ _ => False) _ hh
  have hzero : ∀ i j : Fin 16, decode 16 base16.rows i j = false := by decide +kernel
  intro i j hij
  have he : decode 16 base16.rows i j = true := hij
  rw [hzero i j] at he
  contradiction

#print axioms base16_of_base14
end SelectionProjection.Certificate.General
