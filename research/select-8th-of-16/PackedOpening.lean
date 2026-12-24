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
  unfold packedOpeningCheck at h
  split at h
  · simp only [Bool.and_eq_true,allFin_iff] at h
    obtain ⟨⟨hr,hs⟩,hm⟩ := h
    apply noSelection_weaken (Q:=rel (applyOpening (fun _ _ => false) (data.map (PackedOpeningStep.unpack ‹0<n›))))
    · intro i j hij
      have hh := hm i j
      simp [rel,show P i j = true from hij] at hh
      exact hh
    · exact openingCheck_sound _ _ k b hs (linearGeneralRefCheck_sound hp hr)
  · contradiction
#print axioms packedOpeningCheck_sound
end SelectionProjection.Certificate
