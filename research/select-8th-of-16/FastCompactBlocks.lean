import PlaneParentCoverageCheck
namespace SelectionProjection.Certificate.WideGeneral

/-- A fixed-depth immutable binary tree avoids traversing a giant
literal array on every reference lookup. The mathematical table is
still the exact flattened array, linked by a reusable theorem. -/
inductive BlockTree : ℕ→Type where
  | leaf (v:ℕ):BlockTree 0
  | node {h:ℕ} (a b:BlockTree h):BlockTree (h+1)

def BlockTree.toList : {h:ℕ}→BlockTree h→List ℕ
  | _,.leaf v=>[v]
  | _,.node a b=>a.toList++b.toList

def BlockTree.get : {h:ℕ}→BlockTree h→ℕ→ℕ
  | _,.leaf v,_=>v
  | h+1,.node a b,i=>if i<2^h then a.get i else b.get (i-2^h)

theorem BlockTree.length {h:ℕ} (t:BlockTree h):t.toList.length=2^h := by
  induction t with
  | leaf=>rfl
  | @node h a b ihA ihB=>
    simp [toList,ihA,ihB,Nat.pow_succ,Nat.mul_two]

theorem BlockTree.get_eq {h:ℕ} (t:BlockTree h) {i:ℕ} (hi:i<2^h):
    t.toList[i]?=some (t.get i) := by
  induction t generalizing i with
  | leaf v=>
    have he:i=0:=by omega
    subst i
    rfl
  | @node h a b ihA ihB=>
    simp only [toList,get]
    by_cases hx:i<2^h
    · rw [if_pos hx,List.getElem?_append_left (by rw [length];exact hx)]
      exact ihA hx
    · rw [if_neg hx,List.getElem?_append_right (by rw [length];omega),length]
      apply ihB
      rw [Nat.pow_succ,Nat.mul_two] at hi
      omega

def BlockTree.table {h:ℕ} (t:BlockTree h) (count:ℕ):CompactClaimTable :=
  ⟨t.toList.toArray,count⟩

def BlockTree.fastRecord {h:ℕ} (t:BlockTree h) (i:ℕ):ℕ :=
  laneSlice (t.get (i/256)) 144 (i%256)+2^144*i

theorem BlockTree.fastRecord_eq {h count i:ℕ} (t:BlockTree h)
    (hcount:count≤2^h*256) (hi:i<count):
    t.fastRecord i=(t.table count).record i := by
  unfold fastRecord CompactClaimTable.record CompactClaimTable.raw table
  have hdiv:i/256<2^h:=by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact hi.trans_le hcount
  have hh:=t.get_eq hdiv
  have hget:t.toList.toArray[i/256]! = t.get (i/256):=by
    have hbound:i/256<t.toList.length:=by rw [length]; exact hdiv
    rw [getElem!_pos _ _ (by simpa using hbound)]
    rw [List.getElem?_eq_getElem hbound,Option.some.injEq] at hh
    simpa using hh
  rw [hget]

/-- Gather using an arbitrary fast record implementation, with exact
mathematical linkage to the immutable claim table. -/
theorem fastCompactGather_record {T:CompactClaimTable} {f:ℕ→ℕ} {R:RunTable}
    {A B C k l:ℕ} {coords route:Route}
    (hf:∀ i,i<T.count→f i=T.record i)
    (hR:R.idsValid T.count=true) (hCount:T.count≤2^32)
    (hsize:R.size=2^k) (hA:R.packWith f 256=A)
    (hc:coordTransposeCheck k 8 coords=true)
    (hB:coordRouteWord A (k+8) coords=B)
    (hr:route.all (planeStageValid (2^k))=true)
    (hC:planeRoute B (2^k) 8 route=C) (hl:l<2^k):
    planeWord C (2^k) l 256=T.record (R.lookup (bitRouteMap route l)) := by
  have ht:bitRouteMap route l<2^k:=planeRoute_index_bound hl hr
  have htr:=coordTranspose_extract (W:=A) (l:=bitRouteMap route l) ht hc
  have hidx:bitRouteMap route l<R.size:=by rw [hsize];exact ht
  have hslice:=RunTable.packWith_slice (f:=f) (w:=256) (fun i hi=>by rw [hf i hi]; exact CompactClaimTable.record_bound (hi.trans_le hCount)) hR hidx
  rw [hA,hf _ (RunTable.lookup_idsBound hR hidx)] at hslice
  change planeWord (coordRouteWord A (k+8) coords) (2^k) (bitRouteMap route l) 256=
    laneSlice A 256 (bitRouteMap route l) at htr
  rw [hB,hslice] at htr
  calc
    planeWord C (2^k) l 256=planeWord B (2^k) (bitRouteMap route l) 256 := by
      apply Nat.eq_of_testBit_eq
      intro p
      by_cases hp:p<256
      · simp only [planeWord_bit,hp,decide_true,Bool.true_and]
        rw [←hC]
        exact planeRoute_bit (show p<2^8 from hp) hl hr
      · simp [planeWord_bit,hp]
    _=T.record (R.lookup (bitRouteMap route l)):=htr

#print axioms BlockTree.fastRecord_eq
#print axioms fastCompactGather_record
end SelectionProjection.Certificate.WideGeneral
