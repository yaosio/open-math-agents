import PackedRulesTwin
namespace SelectionProjection.Certificate.Twin

def appendRows (prior : Array PackedClaim) (rows : List (PackedClaim × ℕ)) : Array PackedClaim :=
  rows.foldl (fun a r => a.push r.1) prior

theorem appendRows_sound (prior : Array PackedClaim) (rows : List (PackedClaim × ℕ))
    (hp : ∀ q ∈ prior, q.Sound) (hr : ∀ q ∈ rows, q.1.Sound) :
    ∀ q ∈ appendRows prior rows, q.Sound := by
  induction rows generalizing prior with
  | nil => exact hp
  | cons c cs ih =>
    apply ih (prior.push c.1)
    · intro q hq
      rcases Array.mem_push.mp hq with hq|rfl
      · exact hp q hq
      · exact hr c (by simp)
    · intro q hq
      exact hr q (by simp [hq])

theorem checkedChunk (rules : Array PackedRuleTwin)
    (prior : Array PackedClaim) (rows : List (PackedClaim × ℕ))
    (hp : ∀ q ∈ prior, q.Sound)
    (h : verifyLedger (indexedStep rules) prior rows = true) :
    ∀ q ∈ appendRows prior rows, q.Sound :=
  appendRows_sound prior rows hp
    (verifyLedger_sound (indexedStep rules) (indexedStep_sound rules) prior rows hp h)

#print axioms checkedChunk
end SelectionProjection.Certificate.Twin
