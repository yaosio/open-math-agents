import WordFusedRef
namespace SelectionProjection.Certificate

def wordPairRenameCheck (n m P Q : ℕ) (embed perm : Array ℕ) (rev : Bool) : Bool :=
  let e := fun i => embed[i]!%n
  let f := fun i => perm[i]!%m
  let full := imageWordList (fun _ => true) f (List.range m)
  allNat m (fun i => full.testBit i) &&
  allNat m (fun i=>allNat m (fun j=>
    !(if rev then P.testBit (16*e j+e i) else P.testBit (16*e i+e j)) ||
      Q.testBit (16*f i+f j)))

theorem wordPairRenameCheck_valid {n : ℕ} {P Q : ℕ} {C : PackedCut}
    {perm : Array ℕ} {rev : Bool} (hn : 0<n) (hm : 0<C.m)
    (h : wordPairRenameCheck n C.m P Q C.embed perm rev=true) :
    fastRenameCheck
      (if rev then dual ((C.unpack hn).induced (wordMatrix n P)) else (C.unpack hn).induced (wordMatrix n P))
      (wordMatrix C.m Q) (fun i=>⟨perm[i.val]!%C.m,Nat.mod_lt _ hm⟩)=true := by
  let f : Fin C.m→Fin C.m := fun i=>⟨perm[i.val]!%C.m,Nat.mod_lt _ hm⟩
  let A := if rev then dual ((C.unpack hn).induced (wordMatrix n P)) else (C.unpack hn).induced (wordMatrix n P)
  simp only [wordPairRenameCheck,Bool.and_eq_true,allNat_iff] at h
  have hs : Function.Surjective f := by
    intro i
    obtain ⟨j,hj,_,he⟩ := imageWordList_preimage (h.1 i)
    exact ⟨⟨j,List.mem_range.mp hj⟩,Fin.ext he⟩
  have hi := Finite.injective_iff_surjective.mpr hs
  change fastRenameCheck A (wordMatrix C.m Q) f = true
  simp only [fastRenameCheck,Bool.and_eq_true,allFin_iff]
  constructor
  · intro i j
    by_cases hij : f i=f j
    · have he := hi hij
      simp [he]
    · simp [hij]
  · intro i j
    have hh:=h.2 i j
    cases rev <;> simpa [A,dual,wordMatrix,f,CutData.induced,PackedCut.unpack] using hh
#print axioms wordPairRenameCheck_valid
end SelectionProjection.Certificate
