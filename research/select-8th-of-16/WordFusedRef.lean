import FusedProjectionRef
namespace SelectionProjection.Certificate

/-- Row-major relation as a fixed stride 16 word. This avoids evaluating
array construction and repeated lookups of projected/transposed rows. -/
def wordMatrix (n : ℕ) (w : ℕ) : Matrix n :=
  fun i j => w.testBit (16*i.val+j.val)

def wordRow (w i : ℕ) : ℕ := (w >>> (16*i)) &&& 65535

def wordRows (n w : ℕ) : Array ℕ := mkRows n (wordRow w)

theorem wordRows_eq {n w : ℕ} (hn : n≤16) :
    decode n (wordRows n w)=wordMatrix n w := by
  funext i j
  unfold decode wordRows wordMatrix
  rw [mkRows_get]
  unfold wordRow
  rw [Nat.testBit_and,Nat.testBit_shiftRight]
  have hh : ∀ a : Fin 16, (65535:ℕ).testBit a.val=true := by decide +kernel
  have hj := hh ⟨j.val,j.isLt.trans_le hn⟩
  simpa [hj]

def wordFusedRenameCheck (n m P Q : ℕ) (embed perm : Array ℕ) (rev : Bool) : Bool :=
  let e := fun i => embed[i]!%n
  let f := fun i => perm[i]!%m
  let js := List.range m
  let full := imageWordList (fun _ => true) f js
  allNat m (fun i => full.testBit i) &&
  allNat m (fun i =>
    let a := imageWordList (fun j => if rev then P.testBit (16*e j+e i)
        else P.testBit (16*e i+e j)) f js
    decide (a &&& wordRow Q (f i)=a))

theorem wordFusedRenameCheck_valid {n : ℕ} {P Q : ℕ} {C : PackedCut}
    {perm : Array ℕ} {rev : Bool} (hn : 0<n) (hm : 0<C.m) (h16 : C.m≤16)
    (h : wordFusedRenameCheck n C.m P Q C.embed perm rev=true) :
    fastRenameCheck
      (if rev then dual ((C.unpack hn).induced (wordMatrix n P)) else (C.unpack hn).induced (wordMatrix n P))
      (wordMatrix C.m Q) (fun i=>⟨perm[i.val]!%C.m,Nat.mod_lt _ hm⟩)=true := by
  let f : Fin C.m→Fin C.m := fun i=>⟨perm[i.val]!%C.m,Nat.mod_lt _ hm⟩
  let A := if rev then dual ((C.unpack hn).induced (wordMatrix n P)) else (C.unpack hn).induced (wordMatrix n P)
  simp only [wordFusedRenameCheck,Bool.and_eq_true,allNat_iff,decide_eq_true_eq] at h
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
    cases hp : A i j
    · simp
    · have hj : j.val ∈ List.range C.m := List.mem_range.mpr j.isLt
      let sel:=fun (z : ℕ) => if rev then P.testBit (16*(C.embed[z]!%n)+(C.embed[i.val]!%n))
          else P.testBit (16*(C.embed[i.val]!%n)+(C.embed[z]!%n))
      have hb : sel j.val=true := by
        cases rev <;> simpa [sel,A,dual,CutData.induced,PackedCut.unpack,wordMatrix] using hp
      have hh := imageWordList_has (sel:=sel) (f:=fun z=>perm[z]!%C.m) hj hb
      have hw := (and_eq_left_iff_bits _ _).mp (h.2 i) (f j).val hh
      simp only [wordRow,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at hw
      simp only [Bool.not_true,Bool.false_or]
      exact hw.1
#print axioms wordFusedRenameCheck_valid
#print axioms wordRows_eq
end SelectionProjection.Certificate
