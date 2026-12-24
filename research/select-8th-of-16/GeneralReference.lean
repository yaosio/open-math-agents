import FastReference
import ProjectionCheck
import ExtremeCheck
namespace SelectionProjection.Certificate

structure PackedCut where
  m : ℕ
  d : ℕ
  u : ℕ
  keep : Array ℕ -- sentinel m or greater means omitted
  embed : Array ℕ
  z : Array ℕ
  deriving Inhabited

def PackedCut.unpack {n : ℕ} (C : PackedCut) (hn : 0 < n) : CutData n C.m where
  d := C.d
  u := C.u
  keep i := if h : C.keep[i.val]! < C.m then some ⟨C.keep[i.val]!,h⟩ else none
  embed j := ⟨C.embed[j.val]! % n,Nat.mod_lt _ hn⟩
  z i := ⟨C.z[i.val]! % n,Nat.mod_lt _ hn⟩

structure GeneralRef where
  index : ℕ
  permutation : Array ℕ
  reverse : Bool
  cut : Option PackedCut
  charge : ℕ
  deriving Inhabited

def GeneralRef.smallRef {n : ℕ} (R : GeneralRef) (hn : 0 < n) : Reference n :=
  (R.index,fun i => ⟨R.permutation[i.val]! % n,Nat.mod_lt _ hn⟩)

def reverseRefCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (R : GeneralRef) : Bool :=
  if hn : 0 < n then
    if R.reverse then decide (k < n) && fastRefCheck prior (dual P) (n-1-k) b (R.smallRef hn)
    else fastRefCheck prior P k b (R.smallRef hn)
  else false

theorem reverseRefCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {R : GeneralRef} (hp : ∀ c ∈ prior, c.Sound)
    (h : reverseRefCheck prior P k b R = true) : Hard P k b := by
  unfold reverseRefCheck at h
  split at h
  · rename_i hn
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact dual_sound h.1 (fastRefCheck_sound prior _ _ _ _ hp h.2)
    · exact fastRefCheck_sound prior _ _ _ _ hp h
  · contradiction

def generalRefCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (R : GeneralRef) : Bool :=
  match R.cut with
  | none => reverseRefCheck prior P k b R
  | some C =>
    if hn : 0 < n then
      let K := C.unpack hn
      projectionCheck P K k b R.charge &&
      reverseRefCheck prior (K.induced P) (k-(maskSet n C.d).card) (b-R.charge) R
    else false

theorem generalRefCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {R : GeneralRef} (hp : ∀ c ∈ prior, c.Sound)
    (h : generalRefCheck prior P k b R = true) : Hard P k b := by
  unfold generalRefCheck at h
  split at h
  · exact reverseRefCheck_sound hp h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact projectionCheck_sound h.1 (reverseRefCheck_sound hp h.2)
    · contradiction

#print axioms reverseRefCheck_sound
#print axioms generalRefCheck_sound
end SelectionProjection.Certificate
