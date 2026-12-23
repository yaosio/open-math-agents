import RankThreeSaturationCubic
namespace RankThreeCubicCertificate
open RankThreeSaturationHigh RankThreeSaturationCubic
set_option maxHeartbeats 120000000
set_option maxRecDepth 100000

/-- Explicit finite certificate: the polynomial ratio cannot be an
integer at least the smaller saturation length on the reduced box.
No native_decide or untrusted computation is used. -/
def forbidden (k s:ℕ):Prop := 2≤k ∧ 3≤s ∧ den s k∣num s k ∧ den s k*(s+k)≤num s k
instance (k s:ℕ):Decidable (forbidden k s):=by unfold forbidden;infer_instance

theorem finite_box : ∀ k:Fin 66,∀ s:Fin 195,¬forbidden k.val s.val := by decide

theorem no_cubic {A B s:ℕ} (hs:s.Prime) (hs2:s≠2) (hA:4≤A) (hB:4≤B)
    (hEven:Even A) (hOdd:Odd B):¬Core A B s 3:=by
  intro h
  obtain ⟨k,hk,hK,hsB,hD,hN⟩:=cubic_small hs hs2 hA hB hEven hOdd h
  have hs3:3≤s:=by have hh:=hs.two_le;omega
  exact finite_box ⟨k,by omega⟩ ⟨s,hsB⟩ (show forbidden k s from ⟨hk,hs3,hD,hN⟩)

#print axioms finite_box
#print axioms no_cubic
end RankThreeCubicCertificate
