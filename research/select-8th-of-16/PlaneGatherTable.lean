import CoordinateTranspose
import PackedRunTable
namespace SelectionProjection.Certificate.WideGeneral

/-- A checked column-routing table provides real references to the immutable
global claim table, not merely matching untrusted relation words. The
normalization boundaries allow each bulk equality to be checked separately. -/
theorem planeGather_record {T:PackedClaimTable} {R:RunTable}
    {A B C k l:ℕ} {coords route:Route}
    (hR:R.valid T=true) (hsize:R.size=2^k)
    (hA:R.pack T=A)
    (hc:coordTransposeCheck k 9 coords=true)
    (hB:coordRouteWord A (k+9) coords=B)
    (hr:route.all (planeStageValid (2^k))=true)
    (hC:planeRoute B (2^k) 9 route=C)
    (hl:l<2^k):
    planeWord C (2^k) l 512=T.record (R.lookup (bitRouteMap route l)) := by
  have ht:bitRouteMap route l<2^k:=planeRoute_index_bound hl hr
  have htr:=coordTranspose_extract (W:=A) (l:=bitRouteMap route l) ht hc
  have hslice:=RunTable.pack_slice hR (j:=bitRouteMap route l) (by rw [hsize];exact ht)
  rw [hA] at hslice
  change planeWord (coordRouteWord A (k+9) coords) (2^k) (bitRouteMap route l) 512=laneSlice A 512 (bitRouteMap route l)
    at htr
  rw [hB,hslice] at htr
  calc
    planeWord C (2^k) l 512 =
        planeWord B (2^k) (bitRouteMap route l) 512 := by
      apply Nat.eq_of_testBit_eq
      intro p
      by_cases hp:p<512
      · simp only [planeWord_bit,hp,decide_true,Bool.true_and]
        rw [←hC]
        exact planeRoute_bit (show p<2^9 from hp) hl hr
      · simp [planeWord_bit,hp]
    _=T.record (R.lookup (bitRouteMap route l)):=htr

/-- A table field extracted in parallel corresponds exactly to the usual
scalar field in the gathered record. -/
theorem planeWord_field_crop {W width l total off n:ℕ} (hn:off+n≤total):
    planeWord (W>>>(width*off)) width l n=
      laneSlice (planeWord W width l total>>>off) n 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [planeWord_bit,laneSlice_bit,Nat.mul_zero,Nat.zero_add,Nat.testBit_shiftRight]
  by_cases hi:i<n
  · have htotal:off+i<total:=by omega
    simp only [hi,htotal,decide_true,Bool.true_and,Bool.and_true]
    have he:width*off+(width*i+l)=width*(off+i)+l:=by ring
    rw [he]
  · simp [hi]

#print axioms planeGather_record
#print axioms planeWord_field_crop
end SelectionProjection.Certificate.WideGeneral
