import GlobalCompactClaims
namespace SelectionProjection.Certificate.WideGeneral.GlobalCompactClaims

/-- The final claim in the actual global table is exactly the empty
16-key relation at zero-based rank seven and budget 28. -/
theorem rootIdentity : T.claim 148084=⟨16,7,28,0⟩ := by
  have h:=linked 148084 (by decide)
  have hr:T.raw 148084=BT.fastRecord 148084%2^144:=by
    rw [h,T.record_raw]
  have hraw:BT.fastRecord 148084%2^144=0x70f0000000000000000000000000000000:=by decide +kernel
  unfold CompactClaimTable.claim
  rw [hr,hraw]
  rfl

#print axioms rootIdentity
end SelectionProjection.Certificate.WideGeneral.GlobalCompactClaims
