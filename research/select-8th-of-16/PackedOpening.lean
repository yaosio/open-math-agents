import LinearProjection
import SymmetricCheck
namespace SelectionProjection.Certificate
structure PackedOpeningStep where
  x : ℕ
  y : ℕ
  f : Array ℕ
  deriving Inhabited

def PackedOpeningStep.unpack {n : ℕ} (hn : 0 < n) (s : PackedOpeningStep) : OpeningStep n :=
  ⟨⟨s.x%n,Nat.mod_lt _ hn⟩,⟨s.y%n,Nat.mod_lt _ hn⟩,
    fun i => ⟨s.f[i.val]!%n,Nat.mod_lt _ hn⟩⟩

def packedOpeningCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n)
    (k b : ℕ) (R : GeneralRef) (data : List PackedOpeningStep) : Bool :=
  if hn : 0 < n then
    let empty : Matrix n := fun _ _ => false
    let steps := data.map (PackedOpeningStep.unpack hn)
    linearGeneralRefCheck prior empty k (b+steps.length) R &&
    openingCheck empty steps &&
    allFin n (fun i => allFin n (fun j => !P i j || applyOpening empty steps i j))
  else false

theorem packedOpeningCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {R : GeneralRef} {data : List PackedOpeningStep}
    (hp : ∀ q ∈ prior, q.Sound)
    (h : packedOpeningCheck prior P k b R data = true) : Hard P k b := by
  by_cases hn : 0 < n
  · simp only [packedOpeningCheck,dif_pos hn,Bool.and_eq_true,allFin_iff] at h
    let steps := data.map (PackedOpeningStep.unpack hn)
    let empty : Matrix n := fun _ _ => false
    have h0 : Hard empty k (b+steps.length) := linearGeneralRefCheck_sound hp h.1.1
    have h1 : Hard (applyOpening empty steps) k b :=
      openingCheck_sound empty steps k b h.1.2 h0
    apply noSelection_weaken (Q:=rel (applyOpening empty steps)) _ h1
    intro i j hij
    have hh := h.2 i j
    change (!P i j || applyOpening empty steps i j) = true at hh
    change P i j = true at hij
    rw [hij] at hh
    exact hh
  · simp only [packedOpeningCheck,dif_neg hn,Bool.false_eq_true] at h
#print axioms packedOpeningCheck_sound
end SelectionProjection.Certificate
